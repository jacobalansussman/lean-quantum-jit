#!/usr/bin/env python3
"""
sim/windowed_scale_bench.py — parallel checking of independent local-rewrite certificates.

What this measures: `W` small Lean certificates (a 5-gate -> 4-gate local rewrite on three
adjacent qubits of a 1,024-qubit register) are checked by `W` separate `lean` processes,
once sequentially and once in parallel, and the two wall times are compared.

Each certificate also proves the lifting step explicitly:

    theorem lifted (pre post : Circuit N) :
        (pre ++ origW ++ post) ≡ (pre ++ resW ++ post) := CircuitEquiv.context pre post win_equiv

i.e. the rewrite is sound inside ANY surrounding circuit, of any length, without that
circuit being elaborated.  That is the whole content of "windowed" verification here.

Scope: each window rewrites a local template lifted via `CircuitEquiv.context`; no full
multi-window circuit is materialized or composed into a single end-to-end theorem.

    python3 sim/windowed_scale_bench.py --out results/windowed_scale.json
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Tuple
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"


def emit_window_cert(win_id: int, n_qubits: int, a: int, b: int, c: int) -> str:
    """Emit a self-contained zero-sorry Lean 4 certificate for one local rewrite window inside an n-qubit circuit."""
    return f"""import QuantumJIT.Circuit
open QuantumJIT
namespace WindowCert_{win_id}
abbrev N : Nat := {n_qubits}
abbrev q (k : Nat) (h : k < N := by decide) : Fin N := ⟨k, h⟩
def live : List (Fin N × Fin N) := [(q {a}, q {b}), (q {b}, q {c})]
def origW : Circuit N := [Gate.CX (q {a}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.H (q {c}), Gate.CX (q {b}) (q {c}), Gate.H (q {c})]
def resW  : Circuit N := [Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c}), Gate.CZ (q {b}) (q {c})]
theorem hw_ok : hardwareValid live resW = true := by decide
theorem win_equiv : origW ≡ resW := by
  have hB : [Gate.CX (q {a}) (q {c})] ≡ [Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b})] :=
    (cx_bridge_equiv (q {a}) (q {b}) (q {c}) (by decide) (by decide) (by decide)).symm
  have h1 : ([Gate.CX (q {a}) (q {c}), Gate.CX (q {a}) (q {b})]) ≡
            ([Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})] ++ [Gate.CX (q {a}) (q {b}), Gate.CX (q {a}) (q {b})]) := by
    have t := CircuitEquiv.append hB (CircuitEquiv.refl [Gate.CX (q {a}) (q {b})])
    simpa [List.append_assoc] using t
  have h2 : ([Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})] ++ [Gate.CX (q {a}) (q {b}), Gate.CX (q {a}) (q {b})]) ≡
            [Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})] := by
    have t := CircuitEquiv.append (CircuitEquiv.refl [Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})]) (cx_self_inverse (q {a}) (q {b}))
    simpa using t
  have hLeft := CircuitEquiv.trans h1 h2
  have hRight : [Gate.H (q {c}), Gate.CX (q {b}) (q {c}), Gate.H (q {c})] ≡ [Gate.CZ (q {b}) (q {c})] :=
    cx_h_conjugate_cz (q {b}) (q {c}) (by decide)
  exact CircuitEquiv.append hLeft hRight
theorem lifted (pre post : Circuit N) : (pre ++ origW ++ post) ≡ (pre ++ resW ++ post) :=
  CircuitEquiv.context pre post win_equiv
end WindowCert_{win_id}
"""


def check_one_window(args_tuple: Tuple[int, str, str, Path]) -> Tuple[int, bool, float, str]:
    win_id, src, lean_bin, lean_dir = args_tuple
    t0 = time.perf_counter()
    env = os.environ.copy()
    env["LEAN_PATH"] = str(lean_dir / ".lake" / "build" / "lib" / "lean")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(lean_dir), delete=False) as tf:
        tf.write(src)
        p = Path(tf.name)
    try:
        proc = subprocess.run([lean_bin, str(p)], cwd=str(lean_dir), env=env, capture_output=True, text=True, timeout=30)
        ms = (time.perf_counter() - t0) * 1000.0
        return win_id, proc.returncode == 0, ms, (proc.stderr or proc.stdout).strip()[:200]
    finally:
        p.unlink(missing_ok=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-bin", default=LEAN_BIN)
    ap.add_argument("--lean-dir", default=str(LEAN_DIR))
    ap.add_argument("--n-qubits", type=int, default=1024)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--out", default=str(RESULTS_DIR / "windowed_scale.json"))
    args = ap.parse_args()

    lean_dir = Path(args.lean_dir)
    window_counts = [1, 4, 8, 16, 32]

    def run(jobs, workers: int):
        t0 = time.perf_counter()
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            res = list(pool.map(check_one_window, jobs))
        return (time.perf_counter() - t0) * 1000.0, res

    rows: List[Dict[str, object]] = []
    print(f"=== Independent window certificates (N={args.n_qubits}-qubit register, {args.workers} workers) ===")
    for n_windows in window_counts:
        jobs = []
        for w in range(n_windows):
            base_q = (w * 17) % (args.n_qubits - 4)
            jobs.append((w, emit_window_cert(w, args.n_qubits, base_q, base_q + 1, base_q + 2), args.lean_bin, lean_dir))

        seq_ms, seq_res = run(jobs, 1)              # true sequential baseline
        par_ms, par_res = run(jobs, args.workers)   # parallel
        for res in (seq_res, par_res):
            bad = [r for r in res if not r[1]]
            assert not bad, f"window failures: {bad}"
        seq_each = sorted(ms for _, _, ms, _ in seq_res)

        row = {
            "n_qubits": args.n_qubits,
            "rewrite_windows": n_windows,
            "workers": args.workers,
            "passed_windows": n_windows,
            "sequential_wall_ms": round(seq_ms, 2),
            "parallel_wall_ms": round(par_ms, 2),
            "median_single_window_ms_sequential": round(seq_each[len(seq_each) // 2], 2),
            "speedup_x": round(seq_ms / max(1e-6, par_ms), 2),
        }
        rows.append(row)
        print(
            f"  W={n_windows:>2d} windows | PASS {n_windows}/{n_windows} | sequential={seq_ms:>8.1f} ms | "
            f"parallel={par_ms:>8.1f} ms | speedup={row['speedup_x']:.2f}x"
        )

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps({
        "description": "W independent 5->4-gate window certificates, each lifted with CircuitEquiv.context; "
                       "sequential vs parallel wall time. No large circuit is built.",
        "n_qubits": args.n_qubits, "workers": args.workers, "results": rows}, indent=2), encoding="utf-8")
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
