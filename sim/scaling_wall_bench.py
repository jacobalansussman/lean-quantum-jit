#!/usr/bin/env python3
"""
scaling_wall_bench.py -- checking time of ONE fixed small certificate as the register grows.

For n in {10, 20, 40, 80, 127, 256, 512, 1024} it emits the same 10-gate rewrite (a 4-CNOT
bridge, a CNOT cancellation and an H-CX-H -> CZ fusion, touching six qubits) on an n-qubit
register, with coupling-validity checks on a small local coupler list, and times five cold
`lean` runs.

What it shows: the check time does not depend on n (about 0.12-0.15 s, most of it process
start-up and imports), because the rewrite lemmas are polymorphic in n.  That is the normal
behaviour of symbolic rewrite proofs.  It is NOT evidence about checking large circuits: the
certificate is the same size at every n, and decision-diagram or ZX equivalence checkers
also handle such circuits at these widths.

Output: results/scaling_wall.json.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import statistics
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Tuple
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401


QUBIT_COUNTS = [10, 20, 40, 80, 127, 256, 512, 1024]


def pick_qubits(n: int) -> Tuple[int, int, int, int, int, int]:
    """Return (q0, qa, qb, qc, q_prev, q_last), all distinct and < n.
    For n >= 20, uses exact (0, 14, 15, 16, n-2, n-1).
    For n = 10, uses isomorphic local subgraph (0, 4, 5, 6, 8, 9).
    """
    if n >= 20:
        return (0, 14, 15, 16, n - 2, n - 1)
    return (0, 4, 5, 6, n - 2, n - 1)


def generate_scaling_cert(n: int) -> Tuple[str, List[int]]:
    q0, qa, qb, qc, q_prev, q_last = pick_qubits(n)
    touched = [q0, qa, qb, qc, q_prev, q_last]
    assert len(set(touched)) == 6 and all(0 <= x < n for x in touched)

    code = f"""import QuantumJIT.Circuit

/-!
  Auto-generated {n}-qubit Scaling-Wall Certificate (`sim/scaling_wall_bench.py`).
  Touched qubits: {touched} inside a {n}-qubit Hilbert space (dim = 2^{n}).
  Proves 4-CNOT bridge + trailing CNOT cancellation + `H-CX-H -> CZ` fusion
  with ZERO `sorry` and ZERO classical state-vector simulation.
-/

namespace QuantumJIT.ScalingN{n}

abbrev N : Nat := {n}

abbrev q (k : Nat) (h : k < N := by decide) : Fin N := ⟨k, h⟩

def q0    : Fin N := q {q0}
def qa    : Fin N := q {qa}
def qb    : Fin N := q {qb}
def qc    : Fin N := q {qc}
def qPrev : Fin N := q {q_prev}
def qLast : Fin N := q {q_last}

/-- Live local coupling subgraph after physical coupler `({qa}, {qc})` goes offline. -/
def liveCouplers : List (Fin N × Fin N) :=
  [(q0, qa), (qa, qb), (qb, qc), (qc, qPrev), (qPrev, qLast)]

def preCircuit : Circuit N :=
  [Gate.H q0, Gate.CX q0 qa, Gate.T qa, Gate.CX qc qPrev, Gate.S qPrev]

def origBridgeChunk : Circuit N :=
  [Gate.CX qa qc, Gate.CX qa qb]

def resynthBridgeChunk : Circuit N :=
  [Gate.CX qb qc, Gate.CX qa qb, Gate.CX qb qc]

def origCzChunk : Circuit N :=
  [Gate.H qLast, Gate.CX qPrev qLast, Gate.H qLast]

def resynthCzChunk : Circuit N :=
  [Gate.CZ qPrev qLast]

def origCircuit : Circuit N :=
  preCircuit ++ origBridgeChunk ++ origCzChunk

def resynthCircuit : Circuit N :=
  preCircuit ++ resynthBridgeChunk ++ resynthCzChunk

theorem orig_fails_drifted_hardware :
    hardwareValid liveCouplers origCircuit = false := by
  decide

theorem resynth_passes_drifted_hardware :
    hardwareValid liveCouplers resynthCircuit = true := by
  decide

theorem resynth_equiv : origCircuit ≡ resynthCircuit := by
  unfold origCircuit resynthCircuit origBridgeChunk resynthBridgeChunk origCzChunk resynthCzChunk
  have hBridge :
      [Gate.CX qa qc] ≡ [Gate.CX qb qc, Gate.CX qa qb, Gate.CX qb qc, Gate.CX qa qb] :=
    (cx_bridge_equiv qa qb qc (by decide) (by decide) (by decide)).symm
  have hStep1 :
      ([Gate.CX qa qc] ++ [Gate.CX qa qb]) ≡
      ([Gate.CX qb qc, Gate.CX qa qb, Gate.CX qb qc, Gate.CX qa qb] ++ [Gate.CX qa qb]) :=
    CircuitEquiv.append hBridge (CircuitEquiv.refl [Gate.CX qa qb])
  have hCancel :
      ([Gate.CX qb qc, Gate.CX qa qb, Gate.CX qb qc] ++ [Gate.CX qa qb, Gate.CX qa qb]) ≡
      ([Gate.CX qb qc, Gate.CX qa qb, Gate.CX qb qc] ++ []) :=
    CircuitEquiv.append (CircuitEquiv.refl _) (cx_self_inverse qa qb)
  have hMid :
      [Gate.CX qa qc, Gate.CX qa qb] ≡ [Gate.CX qb qc, Gate.CX qa qb, Gate.CX qb qc] :=
    CircuitEquiv.trans hStep1 (by simpa using hCancel)
  have hCz :
      [Gate.H qLast, Gate.CX qPrev qLast, Gate.H qLast] ≡ [Gate.CZ qPrev qLast] :=
    cx_h_conjugate_cz qPrev qLast (by decide)
  exact CircuitEquiv.append
    (CircuitEquiv.append (CircuitEquiv.refl preCircuit) hMid)
    hCz

end QuantumJIT.ScalingN{n}
"""
    return code, touched


def format_statevector_memory(n: int) -> Dict[str, object]:
    """Compute 2^n * 16 bytes (complex128 state vector) accurately for arbitrary n."""
    # Exact log10(2^n * 16) = (n + 4) * log10(2)
    log10_bytes = (n + 4) * math.log10(2.0)
    exp10 = int(math.floor(log10_bytes))
    mantissa = 10.0 ** (log10_bytes - exp10)
    sci_str = f"{mantissa:.2f}e+{exp10} B"

    exact_bytes = 16 * (1 << n) if n <= 128 else None
    if n < 20:
        human = f"{(16 * (1 << n)) / 1024:.1f} KiB"
    elif n < 30:
        human = f"{(16 * (1 << n)) / (1024**2):.1f} MiB"
    elif n < 40:
        human = f"{(16 * (1 << n)) / (1024**3):.1f} GiB"
    elif n < 50:
        human = f"{(16 * (1 << n)) / (1024**4):.2f} TiB"
    else:
        # Compare to observable universe (~1e80 atoms) for intuition when huge
        human = f"{mantissa:.2f} × 10^{exp10} B"

    return {
        "formula": f"2^{n} * 16 B",
        "log10_bytes": round(log10_bytes, 3),
        "bytes_scientific": sci_str,
        "bytes_human": human,
        "exact_bytes_str": str(exact_bytes) if exact_bytes is not None else None,
        "feasible_classically": n <= 45,
    }


def check_lean_file(lean_bin: str, lean_path: str, file_path: str) -> Tuple[int, float, str, str]:
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    t0 = time.perf_counter()
    proc = subprocess.run(
        [lean_bin, file_path],
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    dt_ms = (time.perf_counter() - t0) * 1000.0
    return proc.returncode, dt_ms, proc.stdout, proc.stderr


def main() -> None:
    parser = argparse.ArgumentParser(description="2^n Scaling Wall Lean 4 Benchmark")
    parser.add_argument("--lean-bin", default=LEAN_BIN)
    parser.add_argument("--lean-dir", default=str(LEAN_ROOT))
    parser.add_argument("--trials", type=int, default=5)
    parser.add_argument("--json-out", default=str(RESULTS_DIR / "scaling_wall.json"))
    args = parser.parse_args()

    lean_path = str(Path(args.lean_dir) / ".lake" / "build" / "lib" / "lean")
    ver = subprocess.run([args.lean_bin, "--version"], capture_output=True, text=True, check=True).stdout.strip()
    print(f"Lean version: {ver}")
    print(f"LEAN_PATH:    {lean_path}")
    print(f"Trials per n: {args.trials}\n")
    print(f"{'n':>5} | {'Touched Qubits':>28} | {'Median ms':>9} | {'Min ms':>8} | {'Max ms':>8} | {'State-Vector RAM':>22} | {'Status'}")
    print("-" * 106)

    entries = []
    with tempfile.TemporaryDirectory(prefix="qjit_scale_") as tmpdir:
        for n in QUBIT_COUNTS:
            code, touched = generate_scaling_cert(n)
            assert "sorry" not in code.lower().replace("zero `sorry`", ""), "Unexpected sorry in certificate!"
            fpath = os.path.join(tmpdir, f"ScalingN{n}.lean")
            with open(fpath, "w", encoding="utf-8") as f:
                f.write(code)

            trial_ms: List[float] = []
            for trial in range(args.trials):
                rc, dt_ms, out, err = check_lean_file(args.lean_bin, lean_path, fpath)
                if rc != 0 or out.strip() or err.strip():
                    raise RuntimeError(
                        f"Lean check failed or warned at n={n}, trial={trial}: rc={rc}\n"
                        f"stdout={out}\nstderr={err}"
                    )
                trial_ms.append(round(dt_ms, 2))

            med = round(statistics.median(trial_ms), 2)
            mn = round(min(trial_ms), 2)
            mx = round(max(trial_ms), 2)
            mean = round(statistics.mean(trial_ms), 2)
            sv = format_statevector_memory(n)

            print(
                f"{n:>5} | {str(touched):>28} | {med:>9.2f} | {mn:>8.2f} | {mx:>8.2f} | "
                f"{sv['bytes_human']:>22} | QED (0 err/warn/sorry)"
            )
            entries.append({
                "n_qubits": n,
                "touched_qubits": touched,
                "trials": args.trials,
                "trial_ms": trial_ms,
                "median_ms": med,
                "min_ms": mn,
                "max_ms": mx,
                "mean_ms": mean,
                "exit_code": 0,
                "warnings": 0,
                "errors": 0,
                "zero_sorry": True,
                "statevector_memory": sv,
                "cert_lines": len(code.splitlines()),
            })

    # Compute scaling ratio n=1024 vs n=10
    med_10 = entries[0]["median_ms"]
    med_1024 = entries[-1]["median_ms"]
    payload = {
        "experiment": "Experiment 1 — The 2^n Scaling Wall Benchmark",
        "lean_version": ver,
        "trials_per_n": args.trials,
        "all_qed_zero_sorry": True,
        "ratio_1024_over_10": round(med_1024 / med_10, 3) if med_10 > 0 else None,
        "results": entries,
    }

    out_path = Path(args.json_out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"\nSaved scaling wall results to {out_path}")


if __name__ == "__main__":
    main()
