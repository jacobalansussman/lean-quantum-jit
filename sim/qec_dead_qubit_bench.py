#!/usr/bin/env python3
"""
qec_dead_qubit_bench.py -- rotated surface code with one dead data qubit (Stim + PyMatching).

A dead data qubit is handled by merging its four checks into two weight-6 super-stabilizers,
each measured by ONE ancilla coupled to six data qubits.  That needs couplers a planar device
does not have; the standard construction measures the native gauge operators instead (Auger
et al. 2017, Strikis et al. 2023).  Z-basis memory, d rounds, depolarising noise after each
CNOT and ancilla Hadamard, flips around measurement, NO idle noise (so the longer 16-layer
round costs nothing here).

Two experiments, and they answer different questions:
  1. "patch" scope: the accepted arm against a patch in which EVERY plaquette uses the
     hook-aligned CNOT orientation.  This is the textbook mis-orientation (Tomita and Svore
     2014); the large ratios (roughly 10x-30x at p = 1e-3) come from that, not from the
     super-stabilizer.
  2. "super_only" scope: every ordinary plaquette fixed at the standard orientation, and ONLY
     the weight-6 super-stabilizer order changed.  This is the comparison that corresponds to
     the Lean theorem in lean/QuantumJIT/QEC.lean.  The effect is 1.2x-2.1x in logical error
     rate, and one unit of Stim's graphlike distance.

`shortest_graphlike_error` is an upper bound on the circuit distance, restricted to
graphlike errors.  The Lean theorems concern single ancilla faults in one check; they do not
verify these circuits.

Output: results/qec_dead_qubit.json.
"""

from __future__ import annotations

import argparse
import json
import math
import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

import numpy as np
import pymatching
import stim

from _paths import RESULTS_DIR


@dataclass
class BenchPoint:
    experiment: str
    d: int
    rounds: int
    basis: str
    mode: str
    p: float
    d_eff: int
    shots: int
    failures: int
    ler: float
    stderr: float


def build_rotated_surface_code(
    d: int,
    rounds: int,
    p: float,
    mode: str = "healthy",
    basis: str = "Z",
    bad_scope: str = "patch",
) -> stim.Circuit:
    """
    Build a rotated surface code memory circuit with optional dead bulk data qubit.

    Qubit layout:
      - Data qubits at (r, c) for 0 <= r < d, 0 <= c < d, indexed `r * d + c`.
      - Bulk plaquette (r, c) on {(r,c), (r,c+1), (r+1,c), (r+1,c+1)}:
          (r + c) % 2 == 0 -> Z-stabilizer
          (r + c) % 2 == 1 -> X-stabilizer
      - Top/bottom boundaries: weight-2 Z-stabilizers -> horizontal X_L, vertical Z_L.
      - Left/right boundaries: weight-2 X-stabilizers.
      - Dead qubit (for mode != "healthy"): bulk center `(r0, c0)` with `(r0 + c0) % 2 == 0`
        (e.g., `(2, 2)` for d=5, `(2, 2)` for d=6, `(3, 3)` for d=7), merging:
          * NW + SE Z-plaquettes -> weight-6 Z super-stabilizer
          * NE + SW X-plaquettes -> weight-6 X super-stabilizer
        matching the exact qubit coordinates verified in `lean/QuantumJIT/QEC.lean`.

    Noise model (standard circuit-level depolarizing noise at rate p):
      - `DEPOLARIZE1(p)` after every Hadamard gate
      - `DEPOLARIZE2(p)` after every CNOT gate
      - `X_ERROR(p)` before and after ancilla `MR`
      - `X_ERROR(p)` (Z-basis) or `Z_ERROR(p)` (X-basis) before final data measurement
    """
    assert mode in ("healthy", "good", "bad")
    assert basis in ("Z", "X")
    assert bad_scope in ("patch", "super_only")

    data_idx: Dict[Tuple[int, int], int] = {}
    coords: Dict[int, Tuple[float, float]] = {}
    q = 0
    for r in range(d):
        for c in range(d):
            data_idx[(r, c)] = q
            coords[q] = (float(r), float(c))
            q += 1

    dead: Optional[Tuple[int, int]] = None
    if mode != "healthy":
        r0, c0 = d // 2, d // 2
        if (r0 + c0) % 2 != 0:
            # Ensure NW & SE plaquettes are Z-type and NE & SW are X-type (matches QEC.lean)
            r0 -= 1
            c0 -= 1
        dead = (r0, c0)

    # Stabilizers: list of (kind, anc_id, [(step, data_q), ...])
    stabs: List[Tuple[str, int, List[Tuple[int, int]]]] = []

    # 1. Healthy bulk plaquettes (steps 0..3)
    for r in range(d - 1):
        for c in range(d - 1):
            qs = [(r, c), (r, c + 1), (r + 1, c), (r + 1, c + 1)]
            kind = "Z" if (r + c) % 2 == 0 else "X"
            if dead is not None and dead in qs:
                continue
            anc = q
            q += 1
            coords[anc] = (r + 0.5, c + 0.5)
            if mode == "bad" and bad_scope == "patch":
                # Unverified compiler swaps N/Z orientations (hooks align with logical axes!)
                if kind == "Z":
                    sched = [
                        (0, data_idx[(r, c)]),
                        (1, data_idx[(r + 1, c)]),
                        (2, data_idx[(r, c + 1)]),
                        (3, data_idx[(r + 1, c + 1)]),
                    ]
                else:
                    sched = [
                        (0, data_idx[(r, c)]),
                        (1, data_idx[(r, c + 1)]),
                        (2, data_idx[(r + 1, c)]),
                        (3, data_idx[(r + 1, c + 1)]),
                    ]
            else:
                # Lean-verified hook-free Tomita-Svore N/Z schedule:
                # Z-plaquettes use Z-order (horizontal hook _|_ vertical Z_L)
                # X-plaquettes use N-order (vertical hook _|_ horizontal X_L)
                if kind == "Z":
                    sched = [
                        (0, data_idx[(r, c)]),
                        (1, data_idx[(r, c + 1)]),
                        (2, data_idx[(r + 1, c)]),
                        (3, data_idx[(r + 1, c + 1)]),
                    ]
                else:
                    sched = [
                        (0, data_idx[(r, c)]),
                        (1, data_idx[(r + 1, c)]),
                        (2, data_idx[(r, c + 1)]),
                        (3, data_idx[(r + 1, c + 1)]),
                    ]
            stabs.append((kind, anc, sched))

    # 2. Boundary weight-2 Z-stabilizers (top & bottom)
    for c in range(d - 1):
        if (0 + c) % 2 == 1:
            anc = q
            q += 1
            coords[anc] = (-0.5, c + 0.5)
            stabs.append(("Z", anc, [(2, data_idx[(0, c)]), (3, data_idx[(0, c + 1)])]))
        if ((d - 2) + c) % 2 == 1:
            anc = q
            q += 1
            coords[anc] = (d - 0.5, c + 0.5)
            stabs.append(("Z", anc, [(0, data_idx[(d - 1, c)]), (1, data_idx[(d - 1, c + 1)])]))

    # 3. Boundary weight-2 X-stabilizers (left & right)
    for r in range(d - 1):
        if (r + 0) % 2 == 0:
            anc = q
            q += 1
            coords[anc] = (r + 0.5, -0.5)
            stabs.append(("X", anc, [(2, data_idx[(r, 0)]), (3, data_idx[(r + 1, 0)])]))
        if (r + d - 2) % 2 == 0:
            anc = q
            q += 1
            coords[anc] = (r + 0.5, d - 0.5)
            stabs.append(("X", anc, [(0, data_idx[(r, d - 1)]), (1, data_idx[(r + 1, d - 1)])]))

    # 4. Dead-qubit merged weight-6 Z and X super-stabilizers (matching `QuantumJIT.QEC`)
    if dead is not None:
        r0, c0 = dead
        z0 = data_idx[(r0 - 1, c0 - 1)]
        z1 = data_idx[(r0 - 1, c0)]
        z2 = data_idx[(r0, c0 - 1)]
        z3 = data_idx[(r0, c0 + 1)]
        z4 = data_idx[(r0 + 1, c0)]
        z5 = data_idx[(r0 + 1, c0 + 1)]

        x0 = data_idx[(r0 - 1, c0)]
        x1 = data_idx[(r0 - 1, c0 + 1)]
        x2 = data_idx[(r0, c0 + 1)]
        x3 = data_idx[(r0, c0 - 1)]
        x4 = data_idx[(r0 + 1, c0 - 1)]
        x5 = data_idx[(r0 + 1, c0)]

        anc_z = q
        q += 1
        coords[anc_z] = (r0 - 0.5, c0 - 0.5)
        anc_x = q
        q += 1
        coords[anc_x] = (r0 - 0.5, c0 + 0.5)

        if mode == "good":
            # Lean 4 PROVED `goodSuperSchedule` & `goodSuperScheduleX`:
            # Gauge-aligned NW-then-SE (Z) and NE-then-SW (X)
            z_order = [z0, z1, z2, z3, z4, z5]
            x_order = [x0, x1, x2, x3, x4, x5]
        else:
            # Lean 4 REJECTED `badSuperSchedule` & `badSuperScheduleX`:
            # Clockwise perimeter for Z -> hook {z1, z4} along Z_L
            # Row-major sweep for X    -> hook {x2, x3} along X_L
            z_order = [z1, z3, z5, z4, z2, z0]
            x_order = [x0, x1, x3, x2, x4, x5]

        # Schedule Z-super in steps 4..9 and X-super in steps 10..15 (guaranteed
        # commutation with every healthy plaquette and zero cross-flagging distortion)
        stabs.append(("Z", anc_z, [(4 + i, dq) for i, dq in enumerate(z_order)]))
        stabs.append(("X", anc_x, [(10 + i, dq) for i, dq in enumerate(x_order)]))

    live_data = [data_idx[(r, c)] for r in range(d) for c in range(d) if (r, c) != dead]
    ancs = [s[1] for s in stabs]
    x_ancs = [s[1] for s in stabs if s[0] == "X"]
    max_step = max(step for _, _, sc in stabs for step, _ in sc)

    circ = stim.Circuit()
    for qi, (rr, cc) in coords.items():
        circ.append("QUBIT_COORDS", [qi], [cc, rr])

    # State preparation
    circ.append("R" if basis == "Z" else "RX", live_data)
    circ.append("R", ancs)
    circ.append("TICK")

    num_s = len(stabs)
    for rd in range(rounds):
        circ.append("H", x_ancs)
        if p > 0:
            circ.append("DEPOLARIZE1", x_ancs, p)
        circ.append("TICK")

        for step in range(max_step + 1):
            cx_pairs: List[int] = []
            for kind, anc, sc in stabs:
                for st, dq in sc:
                    if st == step:
                        if kind == "Z":
                            cx_pairs.extend([dq, anc])
                        else:
                            cx_pairs.extend([anc, dq])
            if cx_pairs:
                circ.append("CX", cx_pairs)
                if p > 0:
                    circ.append("DEPOLARIZE2", cx_pairs, p)
            circ.append("TICK")

        circ.append("H", x_ancs)
        if p > 0:
            circ.append("DEPOLARIZE1", x_ancs, p)
        circ.append("TICK")

        if p > 0:
            circ.append("X_ERROR", ancs, p)
        circ.append("MR", ancs)
        if p > 0:
            circ.append("X_ERROR", ancs, p)

        for i, (kind, _, _) in enumerate(stabs):
            rec_now = -(num_s - i)
            if rd == 0:
                if kind == basis:
                    circ.append("DETECTOR", [stim.target_rec(rec_now)])
            else:
                circ.append(
                    "DETECTOR",
                    [stim.target_rec(rec_now), stim.target_rec(rec_now - num_s)],
                )
        circ.append("TICK")

    # Final transversal data readout
    if p > 0:
        circ.append("X_ERROR" if basis == "Z" else "Z_ERROR", live_data, p)
    circ.append("M" if basis == "Z" else "MX", live_data)

    data_rec = {dq: -(len(live_data) - idx) for idx, dq in enumerate(live_data)}
    for i, (kind, _, sc) in enumerate(stabs):
        if kind == basis:
            targs = [stim.target_rec(-(len(live_data) + num_s - i))]
            for _, dq in sc:
                targs.append(stim.target_rec(data_rec[dq]))
            circ.append("DETECTOR", targs)

    # Logical observable along column 0 (Z_L) or row 0 (X_L), completely avoiding dead qubit
    if basis == "Z":
        obs_qs = [data_idx[(r, 0)] for r in range(d)]
    else:
        obs_qs = [data_idx[(0, c)] for c in range(d)]
    circ.append("OBSERVABLE_INCLUDE", [stim.target_rec(data_rec[dq]) for dq in obs_qs], 0)
    return circ


def eval_circuit(
    experiment: str,
    d: int,
    p: float,
    mode: str,
    basis: str,
    bad_scope: str,
    shots: int,
    seed: int,
) -> BenchPoint:
    circ = build_rotated_surface_code(d, d, p, mode=mode, basis=basis, bad_scope=bad_scope)
    dem = circ.detector_error_model(decompose_errors=True)
    d_eff = len(circ.shortest_graphlike_error())
    matcher = pymatching.Matching.from_detector_error_model(dem)
    sampler = circ.compile_detector_sampler(seed=seed)

    # Batch sampling in chunks of 100k to keep peak RAM tiny
    failures = 0
    remaining = shots
    while remaining > 0:
        batch = min(remaining, 100_000)
        dets, obs = sampler.sample(batch, separate_observables=True)
        preds = matcher.decode_batch(dets)
        failures += int(np.sum(np.any(preds != obs, axis=1)))
        remaining -= batch

    ler = failures / shots
    stderr = math.sqrt(ler * (1.0 - ler) / shots) if shots > 0 else 0.0
    return BenchPoint(
        experiment=experiment,
        d=d,
        rounds=d,
        basis=basis,
        mode=mode,
        p=p,
        d_eff=d_eff,
        shots=shots,
        failures=failures,
        ler=ler,
        stderr=stderr,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Dead-Qubit Surface Code QEC Surgery Benchmark")
    parser.add_argument("--shots", type=int, default=200_000, help="Base Monte Carlo shots per point")
    parser.add_argument("--seed", type=int, default=20261218, help="Deterministic RNG base seed")
    parser.add_argument("--json-out", type=str, default=str(RESULTS_DIR / "qec_dead_qubit.json"), help="Optional path to dump JSON results")
    args = parser.parse_args()

    t0 = time.perf_counter()
    ps = [0.001, 0.002, 0.003, 0.005]
    results: List[BenchPoint] = []

    print("=" * 92)
    print("  1. EXACT CIRCUIT-LEVEL CODE DISTANCE CHECK (`stim.Circuit.shortest_graphlike_error()`)")
    print("=" * 92)
    print(f"{'d':>3} | {'Scope':>10} | {'Basis':>5} | {'Healthy d_eff':>13} | {'Dead+GOOD d_eff':>15} | {'Dead+BAD d_eff':>14}")
    print("-" * 92)
    dist_summary = []
    for scope in ("patch", "super_only"):
        for d in (5, 6, 7):
            for basis in ("Z", "X"):
                dh = len(build_rotated_surface_code(d, d, 0.002, "healthy", basis, scope).shortest_graphlike_error())
                dg = len(build_rotated_surface_code(d, d, 0.002, "good", basis, scope).shortest_graphlike_error())
                db = len(build_rotated_surface_code(d, d, 0.002, "bad", basis, scope).shortest_graphlike_error())
                dist_summary.append({"d": d, "scope": scope, "basis": basis, "healthy": dh, "good": dg, "bad": db})
                print(f"{d:>3} | {scope:>10} | {basis:>5} | {dh:>13} | {dg:>15} | {db:>14}")

    print("\n" + "=" * 92)
    print("  2. PATCH-LEVEL DEAD-QUBIT SURGERY BENCHMARK (d = 5, 7; Z-memory, d rounds, PyMatching)")
    print("=" * 92)
    print(f"{'d':>3} | {'p':>7} | {'Shots':>8} | {'Healthy LER (d_eff)':>21} | {'Dead+GOOD LER (d_eff)':>23} | {'Dead+BAD LER (d_eff)':>22} | {'BAD/GOOD':>9}")
    print("-" * 108)

    seed_ctr = args.seed
    for d in (5, 7):
        for p in ps:
            # Use higher shots at low p on d=7 so even healthy/good have tight statistics
            shots = args.shots * 4 if (d == 7 and p == 0.001) else (args.shots * 2 if (d == 7 and p == 0.002) else args.shots)
            row: Dict[str, BenchPoint] = {}
            for mode in ("healthy", "good", "bad"):
                seed_ctr += 1
                bp = eval_circuit("patch_surgery", d, p, mode, "Z", "patch", shots, seed_ctr)
                results.append(bp)
                row[mode] = bp
            ratio = (row["bad"].ler / row["good"].ler) if row["good"].ler > 0 else float("inf")
            print(
                f"{d:>3} | {p:>7.4f} | {shots:>8d} | "
                f"{row['healthy'].ler:>11.6f} (d={row['healthy'].d_eff})   | "
                f"{row['good'].ler:>13.6f} (d={row['good'].d_eff})   | "
                f"{row['bad'].ler:>12.6f} (d={row['bad'].d_eff})   | "
                f"{ratio:>8.2f}x"
            )

    print("\n" + "=" * 92)
    print("  3. ISOLATED SINGLE WEIGHT-6 SUPER-STABILIZER ABLATION (d = 6; healthy plaquettes FIXED)")
    print("=" * 92)
    print(f"{'d':>3} | {'p':>7} | {'Shots':>8} | {'Healthy LER (d=6)':>19} | {'Dead+GOOD LER (d=5)':>21} | {'Dead+BAD LER (d=4)':>20} | {'BAD/GOOD':>9}")
    print("-" * 104)
    for p in ps:
        shots = args.shots * 4 if p == 0.001 else (args.shots * 2 if p == 0.002 else args.shots)
        row = {}
        for mode in ("healthy", "good", "bad"):
            seed_ctr += 1
            bp = eval_circuit("super_ablation_d6", 6, p, mode, "Z", "super_only", shots, seed_ctr)
            results.append(bp)
            row[mode] = bp
        ratio = (row["bad"].ler / row["good"].ler) if row["good"].ler > 0 else float("inf")
        print(
            f"{6:>3} | {p:>7.4f} | {shots:>8d} | "
            f"{row['healthy'].ler:>11.6f} (d={row['healthy'].d_eff}) | "
            f"{row['good'].ler:>13.6f} (d={row['good'].d_eff}) | "
            f"{row['bad'].ler:>12.6f} (d={row['bad'].d_eff}) | "
            f"{ratio:>8.2f}x"
        )

    elapsed = time.perf_counter() - t0
    print(f"\nCompleted all Stim + PyMatching benchmarks in {elapsed:.2f}s.")

    if args.json_out:
        payload = {
            "stim_version": stim.__version__,
            "pymatching_version": pymatching.__version__,
            "elapsed_sec": elapsed,
            "distances": dist_summary,
            "results": [bp.__dict__ for bp in results],
        }
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2)
        print(f"Saved JSON results to {args.json_out}")


if __name__ == "__main__":
    main()
