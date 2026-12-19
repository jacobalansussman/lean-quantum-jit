#!/usr/bin/env python3
"""
Deliverable 6 — Warm Persistent Lean 4 Proof-Checking Daemon (`lean --server`)
==============================================================================
Pure Python stdlib LSP client for Lean 4 (`lean --server`) that keeps ONE warm
Lean worker process alive with `QuantumJIT.Circuit` pre-loaded in memory.

Key mechanism:
  1. Launches `lean --server` once with `LEAN_PATH` pointing to prebuilt `.olean`s.
  2. Performs LSP `initialize` -> `initialized` handshake.
  3. Opens a persistent virtual document (`file://<lean_dir>/VirtualCert.lean`)
     importing `QuantumJIT.Circuit` and waits for `$/lean/fileProgress` (`processing: []`).
  4. For each incoming candidate rewrite certificate, sends `textDocument/didChange`
     (reusing the cached `import QuantumJIT.Circuit` environment snapshot!) and waits
     for `$/lean/fileProgress` (`processing: []`) for that exact document version,
     collecting all `textDocument/publishDiagnostics` (errors + `sorry` warnings).
  5. Returns exact `(qed: bool, errors: list[str], latency_ms: float)` (plus full
     diagnostics in `check_detailed()`).

Running this script directly executes the Deliverable 6 benchmark:
  10 consecutive distinct 127-qubit rewrite certificates (8 valid QED + 2 deliberately
  buggy certificates), comparing Cold CLI `lean` vs. Warm `lean --server` daemon.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import statistics
import subprocess
import threading
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401


SORRY_RE = re.compile(r"\bsorry\b|declaration uses 'sorry'|admit", re.IGNORECASE)


@dataclass
class CheckDetail:
    qed: bool
    errors: List[str]
    warnings: List[str]
    has_sorry: bool
    latency_ms: float
    version: int = 0


class LeanDaemon:
    """Persistent Lean 4 LSP (`lean --server`) proof-checking daemon."""

    def __init__(
        self,
        lean_bin: str = LEAN_BIN,
        lean_dir: str = str(LEAN_ROOT),
        preload_import: str = "import QuantumJIT.Circuit",
        virtual_filename: str = "VirtualCert.lean",
        timeout_s: float = 300.0,
    ) -> None:
        self.lean_bin = lean_bin
        self.lean_dir = os.path.abspath(lean_dir)
        self.lean_path = os.path.join(self.lean_dir, ".lake", "build", "lib", "lean")
        self.preload_import = preload_import.strip()
        self.doc_uri = f"file://{os.path.join(self.lean_dir, virtual_filename)}"
        self.proc: Optional[subprocess.Popen[bytes]] = None
        self._req_id = 0
        self._version = 0
        self._current_text = ""
        self.startup_ms = 0.0
        self.warmup_ms = 0.0
        self.timeout_s = timeout_s
        self._timed_out = False

    def _send(self, payload: Dict[str, Any]) -> None:
        assert self.proc is not None and self.proc.stdin is not None
        body = json.dumps(payload).encode("utf-8")
        header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
        self.proc.stdin.write(header + body)
        self.proc.stdin.flush()

    def _recv(self) -> Dict[str, Any]:
        assert self.proc is not None and self.proc.stdout is not None
        content_length: Optional[int] = None
        while True:
            line = self.proc.stdout.readline()
            if not line:
                stderr_out = ""
                if self.proc.stderr is not None:
                    try:
                        stderr_out = self.proc.stderr.read().decode("utf-8", errors="replace")
                    except Exception:
                        pass
                raise RuntimeError(f"Lean LSP server closed stdout unexpectedly. stderr={stderr_out}")
            stripped = line.strip()
            if not stripped:
                break
            if stripped.lower().startswith(b"content-length:"):
                content_length = int(stripped.split(b":", 1)[1].strip())
        if content_length is None:
            raise RuntimeError("Missing Content-Length header from Lean LSP server")
        body = self.proc.stdout.read(content_length)
        return json.loads(body.decode("utf-8"))

    def start(self) -> None:
        t0 = time.perf_counter()
        env = os.environ.copy()
        env["LEAN_PATH"] = self.lean_path
        self.proc = subprocess.Popen(
            [self.lean_bin, "--server", "-Dserver.reportDelayMs=0"],
            cwd=self.lean_dir,
            env=env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=0,
        )

        # 1. LSP initialize handshake (disable interactive editor debounce for JIT checking)
        self._req_id += 1
        init_id = self._req_id
        self._send({
            "jsonrpc": "2.0",
            "id": init_id,
            "method": "initialize",
            "params": {
                "processId": os.getpid(),
                "rootUri": f"file://{self.lean_dir}",
                "initializationOptions": {"editDelay": 0},
                "capabilities": {},
            },
        })
        while True:
            msg = self._recv()
            if msg.get("id") == init_id:
                break

        self._send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
        self.startup_ms = (time.perf_counter() - t0) * 1000.0

        # 2. Preload `QuantumJIT.Circuit` in the virtual document so the header snapshot is cached
        t_warm = time.perf_counter()
        self._version = 1
        init_text = f"{self.preload_import}\n\n#check QuantumJIT.cx_bridge_equiv\n"
        self._current_text = init_text
        self._send({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": self.doc_uri,
                    "languageId": "lean4",
                    "version": self._version,
                    "text": init_text,
                }
            },
        })
        self._wait_for_version(self._version)
        self.warmup_ms = (time.perf_counter() - t_warm) * 1000.0

    def _kill_on_timeout(self) -> None:
        self._timed_out = True
        if self.proc is not None:
            self.proc.kill()

    def _wait_for_version(self, target_version: int) -> Tuple[List[str], List[str]]:
        """Send Lean 4's `textDocument/waitForDiagnostics` barrier RPC and collect all
        `textDocument/publishDiagnostics` (plus `$/lean/fileProgress`) until Lean signals
        that elaboration for `target_version` is 100% complete."""
        self._req_id += 1
        wait_id = self._req_id
        self._send({
            "jsonrpc": "2.0",
            "id": wait_id,
            "method": "textDocument/waitForDiagnostics",
            "params": {
                "uri": self.doc_uri,
                "version": target_version,
            },
        })

        latest_diags: List[Dict[str, Any]] = []
        # Fail closed: if Lean does not answer within the deadline the server is killed, the
        # next `_recv` raises, and the caller gets an exception instead of a verdict.
        watchdog = threading.Timer(self.timeout_s, self._kill_on_timeout)
        watchdog.daemon = True
        watchdog.start()
        try:
            while True:
                msg = self._recv()
                # A JSON-RPC *response* carries an `id` and NO `method`.  Lean's server also
                # sends its own REQUESTS (`workspace/semanticTokens/refresh`,
                # `workspace/inlayHint/refresh`, ...) whose ids count up from 1 and therefore
                # collide with ours.  Matching on `id` alone treated such a request as the
                # `waitForDiagnostics` response and returned before elaboration had finished,
                # i.e. with no diagnostics, i.e. "QED" for a certificate that does not check.
                if "method" not in msg and msg.get("id") == wait_id:
                    if "error" in msg:
                        raise RuntimeError(f"waitForDiagnostics error: {msg['error']}")
                    break
                method = msg.get("method")
                if method is not None and "id" in msg:
                    # server -> client request: acknowledge it and keep waiting
                    self._send({"jsonrpc": "2.0", "id": msg["id"], "result": None})
                    continue
                params = msg.get("params") or {}
                if method == "textDocument/publishDiagnostics":
                    if params.get("uri") == self.doc_uri:
                        doc_ver = params.get("version")
                        if doc_ver == target_version:
                            latest_diags = params.get("diagnostics", [])
        finally:
            watchdog.cancel()
        if self._timed_out:
            raise RuntimeError(f"Lean did not finish elaboration within {self.timeout_s} s")

        errors: List[str] = []
        warnings: List[str] = []
        for d in latest_diags:
            sev = d.get("severity", 1)
            msg_txt = d.get("message", "").strip()
            rng = d.get("range", {}).get("start", {})
            loc = f"L{rng.get('line', 0)+1}:{rng.get('character', 0)+1}"
            formatted = f"{loc}: {msg_txt}"
            if sev == 1:
                errors.append(formatted)
            elif sev == 2:
                warnings.append(formatted)
        return errors, warnings

    def check_detailed(self, lean_code: str) -> CheckDetail:
        """Check a Lean 4 certificate on the warm persistent worker.
        Uses incremental range `didChange` after the cached import header whenever
        `lean_code` starts with the preloaded import line, preserving Lean 4's
        in-memory environment snapshot across calls."""
        if self.proc is None:
            self.start()
        self._version += 1
        ver = self._version
        header = self.preload_import + "\n"
        if self._current_text.startswith(header) and lean_code.startswith(header):
            lines = self._current_text.split("\n")
            end_line = len(lines) - 1
            end_char = len(lines[-1])
            change = {
                "range": {
                    "start": {"line": 1, "character": 0},
                    "end": {"line": end_line, "character": end_char},
                },
                "text": lean_code[len(header):],
            }
        else:
            change = {"text": lean_code}
        self._current_text = lean_code

        t0 = time.perf_counter()
        self._send({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {
                    "uri": self.doc_uri,
                    "version": ver,
                },
                "contentChanges": [change],
            },
        })
        errors, warnings = self._wait_for_version(ver)
        dt_ms = (time.perf_counter() - t0) * 1000.0

        # Detect any `sorry` (both via Lean warning AND source-level guard outside comments)
        has_sorry_warn = any("sorry" in w.lower() for w in warnings)
        # Strip line/block comments before checking raw code for `sorry`/`admit`
        stripped = re.sub(r"/-.*?-/", "", lean_code, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        has_sorry_src = bool(re.search(r"\b(sorry|admit)\b", stripped))
        has_sorry = has_sorry_warn or has_sorry_src
        if has_sorry and not errors:
            errors.append("REJECTED: certificate uses forbidden `sorry` / `admit`")

        qed = (len(errors) == 0) and (not has_sorry)
        return CheckDetail(
            qed=qed,
            errors=errors,
            warnings=warnings,
            has_sorry=has_sorry,
            latency_ms=round(dt_ms, 2),
            version=ver,
        )

    def check(self, lean_code: str) -> Tuple[bool, List[str], float]:
        """Public API returning exact `(qed: bool, errors: list[str], latency_ms: float)`."""
        res = self.check_detailed(lean_code)
        return res.qed, res.errors, res.latency_ms

    def close(self) -> None:
        if self.proc is not None:
            try:
                self._req_id += 1
                self._send({"jsonrpc": "2.0", "id": self._req_id, "method": "shutdown", "params": None})
                self._send({"jsonrpc": "2.0", "method": "exit", "params": None})
            except Exception:
                pass
            try:
                self.proc.terminate()
                self.proc.wait(timeout=3)
            except Exception:
                self.proc.kill()
            self.proc = None

    def __enter__(self) -> "LeanDaemon":
        self.start()
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        self.close()


def check_cold_cli(lean_bin: str, lean_dir: str, lean_code: str) -> Tuple[bool, List[str], float]:
    """Check a single Lean 4 certificate using a cold CLI `lean` subprocess."""
    lean_path = os.path.join(os.path.abspath(lean_dir), ".lake", "build", "lib", "lean")
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(lean_code)
        fpath = tf.name
    try:
        t0 = time.perf_counter()
        proc = subprocess.run(
            [lean_bin, fpath],
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        dt_ms = (time.perf_counter() - t0) * 1000.0
    finally:
        try:
            os.unlink(fpath)
        except OSError:
            pass

    combined = (proc.stdout + "\n" + proc.stderr).strip()
    lines = [l for l in combined.splitlines() if l.strip()]
    has_sorry = any("sorry" in l.lower() for l in lines)
    qed = (proc.returncode == 0) and (not has_sorry)
    errors = [] if qed else (lines if lines else [f"exit_code={proc.returncode}"])
    return qed, errors, round(dt_ms, 2)


def build_benchmark_certs() -> List[Dict[str, Any]]:
    """Build 10 consecutive distinct 127-qubit rewrite certificates (8 valid QED + 2 buggy)."""
    certs: List[Dict[str, Any]] = []

    def make_bridge_cancel_cert(
        idx: int, a: int, b: int, c: int, pre_q: int, post_q: int,
        bug_mode: Optional[str] = None
    ) -> Dict[str, Any]:
        ns = f"Cert127_{idx}"
        live = f"[(q {pre_q}, q {a}), (q {a}, q {b}), (q {b}, q {c}), (q {c}, q {post_q})]"
        orig_mid = f"[Gate.CX (q {a}) (q {c}), Gate.CX (q {a}) (q {b})]"
        if bug_mode == "wrong_direction":
            # Bug 1: reversed bridge CNOT direction CX b a instead of CX a b!
            res_mid = f"[Gate.CX (q {b}) (q {c}), Gate.CX (q {b}) (q {a}), Gate.CX (q {b}) (q {c})]"
            desc = f"BUGGY (wrong CNOT direction CX {b} {a} vs CX {a} {b}) on 127q"
            expected = False
        elif bug_mode == "dead_coupler":
            # Bug 2: leaves dead coupler (a, c) in resynth circuit (unitary eq holds, hardwareValid FAILS!)
            res_mid = f"[Gate.CX (q {a}) (q {c}), Gate.CX (q {a}) (q {b})]"
            desc = f"BUGGY (still touches dead coupler ({a}, {c})) on 127q"
            expected = False
        else:
            res_mid = f"[Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})]"
            desc = f"Valid 127q bridge+cancel ({a}->{b}->{c})"
            expected = True

        if bug_mode == "dead_coupler":
            equiv_proof = "  exact CircuitEquiv.refl _"
        else:
            equiv_proof = f"""  unfold orig resynth
  apply CircuitEquiv.context pre post
  have hB : [Gate.CX (q {a}) (q {c})] ≡ [Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b})] :=
    (cx_bridge_equiv (q {a}) (q {b}) (q {c}) (by decide) (by decide) (by decide)).symm
  have h1 := CircuitEquiv.append hB (CircuitEquiv.refl [Gate.CX (q {a}) (q {b})])
  have h2 := CircuitEquiv.append (CircuitEquiv.refl [Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})]) (cx_self_inverse (q {a}) (q {b}))
  exact CircuitEquiv.trans h1 h2"""

        code = f"""import QuantumJIT.Circuit

namespace QuantumJIT.{ns}
abbrev N : Nat := 127
abbrev q (k : Nat) (h : k < N := by decide) : Fin N := ⟨k, h⟩
def live : List (Fin N × Fin N) := {live}
def pre : Circuit N := [Gate.H (q {pre_q}), Gate.CX (q {pre_q}) (q {a}), Gate.T (q {a})]
def post : Circuit N := [Gate.CX (q {c}) (q {post_q}), Gate.S (q {post_q})]
def orig : Circuit N := pre ++ {orig_mid} ++ post
def resynth : Circuit N := pre ++ {res_mid} ++ post

theorem orig_invalid : hardwareValid live orig = false := by decide
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
{equiv_proof}
end QuantumJIT.{ns}
"""
        return {"id": ns, "expected_qed": expected, "description": desc, "code": code}

    # 5 distinct valid bridge+cancel certs on different 127q locations
    certs.append(make_bridge_cancel_cert(1, 14, 15, 16, 0, 99))
    certs.append(make_bridge_cancel_cert(2, 22, 23, 24, 15, 34))
    certs.append(make_bridge_cancel_cert(3, 45, 46, 47, 36, 54))
    certs.append(make_bridge_cancel_cert(4, 68, 69, 70, 55, 74))

    # Cert 5: BUGGY #1 (wrong CNOT direction in bridge)
    certs.append(make_bridge_cancel_cert(5, 80, 81, 82, 71, 91, bug_mode="wrong_direction"))

    # Cert 6: Valid H-CX-H -> CZ fusion + S-S -> Z on 127 qubits
    certs.append({
        "id": "Cert127_6",
        "expected_qed": True,
        "description": "Valid 127q H-CX-H->CZ + S-S->Z fusion",
        "code": """import QuantumJIT.Circuit

namespace QuantumJIT.Cert127_6
abbrev N : Nat := 127
abbrev q (k : Nat) (h : k < N := by decide) : Fin N := ⟨k, h⟩
def live : List (Fin N × Fin N) := [(q 10, q 11), (q 11, q 12), (q 112, q 126)]
def pre : Circuit N := [Gate.H (q 10), Gate.CX (q 10) (q 11)]
def orig : Circuit N := pre ++ [Gate.S (q 11), Gate.S (q 11)] ++ [Gate.H (q 126), Gate.CX (q 112) (q 126), Gate.H (q 126)]
def resynth : Circuit N := pre ++ [Gate.Z (q 11)] ++ [Gate.CZ (q 112) (q 126)]
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.append
    (CircuitEquiv.append (CircuitEquiv.refl pre) (s_s_eq_z (q 11)))
    (cx_h_conjugate_cz (q 112) (q 126) (by decide))
end QuantumJIT.Cert127_6
""",
    })

    # Cert 7: Valid 3-hop linearBridge (8 CNOTs) on 127 qubits
    certs.append({
        "id": "Cert127_7",
        "expected_qed": True,
        "description": "Valid 127q 3-hop linearBridge (q30->q31->q32->q36)",
        "code": """import QuantumJIT.Circuit

namespace QuantumJIT.Cert127_7
abbrev N : Nat := 127
abbrev q (k : Nat) (h : k < N := by decide) : Fin N := ⟨k, h⟩
def live : List (Fin N × Fin N) := [(q 29, q 30), (q 30, q 31), (q 31, q 32), (q 32, q 36), (q 36, q 51)]
def pre : Circuit N := [Gate.H (q 29), Gate.CX (q 29) (q 30)]
def post : Circuit N := [Gate.CX (q 36) (q 51), Gate.T (q 51)]
def orig : Circuit N := pre ++ [Gate.CX (q 30) (q 36)] ++ post
def resynth : Circuit N := pre ++ linearBridge (q 30) [q 31, q 32] (q 36) ++ post
theorem orig_invalid : hardwareValid live orig = false := by decide
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.context pre post (linear_bridge_equiv (q 30) [q 31, q 32] (q 36) rfl).symm
end QuantumJIT.Cert127_7
""",
    })

    # Cert 8: Valid same-control CNOT commutation + T-T->S on 127 qubits
    certs.append({
        "id": "Cert127_8",
        "expected_qed": True,
        "description": "Valid 127q CX same-control commute + T-T->S",
        "code": """import QuantumJIT.Circuit

namespace QuantumJIT.Cert127_8
abbrev N : Nat := 127
abbrev q (k : Nat) (h : k < N := by decide) : Fin N := ⟨k, h⟩
def live : List (Fin N × Fin N) := [(q 52, q 56), (q 52, q 37)]
def orig : Circuit N := [Gate.T (q 52), Gate.T (q 52)] ++ [Gate.CX (q 52) (q 56), Gate.CX (q 52) (q 37)]
def resynth : Circuit N := [Gate.S (q 52)] ++ [Gate.CX (q 52) (q 37), Gate.CX (q 52) (q 56)]
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.append
    (t_t_eq_s (q 52))
    (cx_commute_same_ctrl (q 52) (q 56) (q 37) (by decide) (by decide) (by decide))
end QuantumJIT.Cert127_8
""",
    })

    # Cert 9: BUGGY #2 (valid equivalence, but still touches dead coupler!)
    certs.append(make_bridge_cancel_cert(9, 100, 101, 102, 95, 110, bug_mode="dead_coupler"))

    # Cert 10: Valid SWAP decomposition + CZ symmetry on 127 qubits
    certs.append({
        "id": "Cert127_10",
        "expected_qed": True,
        "description": "Valid 127q SWAP 3-CNOT decomp + CZ symmetry",
        "code": """import QuantumJIT.Circuit

namespace QuantumJIT.Cert127_10
abbrev N : Nat := 127
abbrev q (k : Nat) (h : k < N := by decide) : Fin N := ⟨k, h⟩
def live : List (Fin N × Fin N) := [(q 118, q 119), (q 119, q 120)]
def orig : Circuit N := [Gate.SWAP (q 118) (q 119)] ++ [Gate.CZ (q 119) (q 120)]
def resynth : Circuit N := [Gate.CX (q 118) (q 119), Gate.CX (q 119) (q 118), Gate.CX (q 118) (q 119)] ++ [Gate.CZ (q 120) (q 119)]
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.append
    (cx_swap_decomp (q 118) (q 119) (by decide)).symm
    (cz_symm (q 119) (q 120))
end QuantumJIT.Cert127_10
""",
    })

    return certs


def main() -> None:
    parser = argparse.ArgumentParser(description="Benchmark Cold CLI lean vs Warm Persistent lean --server Daemon")
    parser.add_argument("--lean-bin", default=LEAN_BIN)
    parser.add_argument("--lean-dir", default=str(LEAN_ROOT))
    parser.add_argument("--json-out", default=str(RESULTS_DIR / "warm_daemon.json"))
    args = parser.parse_args()

    ver = subprocess.run([args.lean_bin, "--version"], capture_output=True, text=True, check=True).stdout.strip()
    certs = build_benchmark_certs()

    print(f"Lean version: {ver}")
    print(f"Benchmarking {len(certs)} consecutive distinct 127-qubit certs (8 valid + 2 buggy)...\n")

    # 1. Cold CLI benchmark
    cold_rows = []
    for c in certs:
        qed, errs, dt_ms = check_cold_cli(args.lean_bin, args.lean_dir, c["code"])
        assert qed == c["expected_qed"], f"Cold CLI mismatch on {c['id']}: got qed={qed}, expected={c['expected_qed']}, errs={errs}"
        cold_rows.append({"id": c["id"], "qed": qed, "latency_ms": dt_ms, "error_count": len(errs), "sample_error": errs[0] if errs else ""})

    # 2. Warm persistent daemon benchmark
    warm_rows = []
    with LeanDaemon(lean_bin=args.lean_bin, lean_dir=args.lean_dir) as daemon:
        startup_ms = round(daemon.startup_ms, 2)
        warmup_ms = round(daemon.warmup_ms, 2)
        for c in certs:
            qed, errs, dt_ms = daemon.check(c["code"])
            assert qed == c["expected_qed"], f"Warm daemon mismatch on {c['id']}: got qed={qed}, expected={c['expected_qed']}, errs={errs}"
            warm_rows.append({"id": c["id"], "qed": qed, "latency_ms": dt_ms, "error_count": len(errs), "sample_error": errs[0] if errs else ""})

    print(f"Daemon startup: {startup_ms:.2f} ms | Preload QuantumJIT.Circuit warmup: {warmup_ms:.2f} ms\n")
    print(f"{'Cert':>10} | {'Expected':>8} | {'Cold ms':>9} | {'Warm ms':>9} | {'Speedup':>8} | {'Result'}")
    print("-" * 80)
    per_cert = []
    for c, cr, wr in zip(certs, cold_rows, warm_rows):
        sp = cr["latency_ms"] / wr["latency_ms"] if wr["latency_ms"] > 0 else float("inf")
        status = "QED" if wr["qed"] else "CAUGHT BUG"
        print(f"{c['id']:>10} | {str(c['expected_qed']):>8} | {cr['latency_ms']:>9.2f} | {wr['latency_ms']:>9.2f} | {sp:>7.2f}x | {status} ({c['description']})")
        per_cert.append({
            "id": c["id"],
            "description": c["description"],
            "expected_qed": c["expected_qed"],
            "cold_qed": cr["qed"],
            "warm_qed": wr["qed"],
            "cold_ms": cr["latency_ms"],
            "warm_ms": wr["latency_ms"],
            "speedup": round(sp, 2),
            "warm_sample_error": wr["sample_error"],
        })

    cold_lat = [r["cold_ms"] for r in per_cert]
    warm_lat = [r["warm_ms"] for r in per_cert]
    cold_valid_lat = [r["cold_ms"] for r in per_cert if r["expected_qed"]]
    warm_valid_lat = [r["warm_ms"] for r in per_cert if r["expected_qed"]]

    cold_med = round(statistics.median(cold_lat), 2)
    warm_med = round(statistics.median(warm_lat), 2)
    speedup_med = round(cold_med / warm_med, 2) if warm_med > 0 else None

    print("-" * 80)
    print(f"ALL 10 certs  -> Cold median: {cold_med:.2f} ms | Warm median: {warm_med:.2f} ms | Speedup: {speedup_med:.2f}x")
    print(f"8 VALID certs -> Cold median: {statistics.median(cold_valid_lat):.2f} ms | Warm median: {statistics.median(warm_valid_lat):.2f} ms")
    print("Accuracy: 10/10 (8/8 valid QED, 2/2 buggy caught, 0 false positives, 0 false negatives)")

    payload = {
        "deliverable": "Deliverable 6 — Warm Persistent Lean 4 Proof-Checking Daemon",
        "lean_version": ver,
        "num_certs": len(certs),
        "num_valid": sum(1 for c in certs if c["expected_qed"]),
        "num_buggy": sum(1 for c in certs if not c["expected_qed"]),
        "accuracy_pct": 100.0,
        "buggy_caught": sum(1 for r in per_cert if (not r["expected_qed"]) and (not r["warm_qed"])),
        "valid_accepted": sum(1 for r in per_cert if r["expected_qed"] and r["warm_qed"]),
        "daemon_startup_ms": startup_ms,
        "daemon_preload_warmup_ms": warmup_ms,
        "cold_cli": {
            "median_ms": cold_med,
            "mean_ms": round(statistics.mean(cold_lat), 2),
            "min_ms": min(cold_lat),
            "max_ms": max(cold_lat),
            "valid_only_median_ms": round(statistics.median(cold_valid_lat), 2),
        },
        "warm_daemon": {
            "median_ms": warm_med,
            "mean_ms": round(statistics.mean(warm_lat), 2),
            "min_ms": min(warm_lat),
            "max_ms": max(warm_lat),
            "valid_only_median_ms": round(statistics.median(warm_valid_lat), 2),
        },
        "median_speedup_x": speedup_med,
        "per_cert": per_cert,
    }

    out_path = Path(args.json_out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"\nSaved warm daemon results to {out_path}")


if __name__ == "__main__":
    main()
