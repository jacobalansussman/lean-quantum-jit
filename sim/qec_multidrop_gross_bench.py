#!/usr/bin/env python3
"""
qec_multidrop_gross_bench.py -- (A) rotated surface codes with several dead data qubits;
(B) a first Gross-code experiment with a plain BP decoder.

Part A.  d = 5, 7, 9 with 1-3 non-adjacent bulk dead data qubits, Stim + PyMatching,
100k-400k shots, p in {0.001, 0.002, 0.003, 0.005}.  Same construction and caveats as
sim/qec_dead_qubit_bench.py: one ancilla per weight-6 super-stabilizer, no idle noise, and a
patch-level "bad" arm that mis-orients EVERY plaquette, which is where the large ratios come
from.  At d = 9 and p = 1e-3 the accepted arm fails 1-3 times in 400k shots, so those ratios
have confidence intervals spanning one to two orders of magnitude and change from run to run
(10x in one run, 40x in another).

Part B.  Builds the Gross [[144,12,12]] code on Z_6 x Z_12, removes one data qubit, and
compares interleaved with block-grouped CNOT order using a min-sum BP decoder WITHOUT OSD.
Superseded by sim/self_healing_qldpc_bench.py (BP+OSD).  The Part B logical error rates are
dominated by BP non-convergence and include a gauge degree of freedom of the deformed code;
do not quote them.  `search_for_undetectable_logical_errors` returns an upper bound on the
circuit distance, not the distance.

Output: results/qec_multidrop_gross.json.
"""

from __future__ import annotations

import argparse
import json
import math
import time
from collections import Counter
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
import pymatching
from scipy import sparse
import stim
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401


# ==============================================================================
# PART A: MULTI-DROPOUT ROTATED SURFACE CODES (d = 5, 7, 9)
# ==============================================================================

@dataclass
class SurfacePoint:
    config: str
    d: int
    num_dead: int
    dead_qubits: List[Tuple[int, int]]
    dropout_pct: float
    rounds: int
    basis: str
    scope: str
    mode: str
    p: float
    d_eff: int
    shots: int
    failures: int
    ler: float
    stderr: float


def build_multidrop_surface_code(
    d: int,
    rounds: int,
    p: float,
    dead_qubits: Sequence[Tuple[int, int]],
    mode: str = "healthy",
    basis: str = "Z",
    bad_scope: str = "patch",
) -> stim.Circuit:
    """Build rotated surface code memory circuit supporting multiple bulk dead qubits."""
    assert mode in ("healthy", "good", "bad")
    assert basis in ("Z", "X")
    assert bad_scope in ("patch", "super_only")

    dead_set: Set[Tuple[int, int]] = set() if mode == "healthy" else set(dead_qubits)
    for r0, c0 in dead_set:
        assert 1 <= r0 <= d - 2 and 1 <= c0 <= d - 2, f"Dead qubit {(r0, c0)} must be in bulk"
        assert (r0 + c0) % 2 == 0, f"Dead qubit {(r0, c0)} must satisfy (r+c)%2==0"

    # Verify removed plaquettes of distinct dead qubits do not overlap
    dead_list = sorted(dead_set)
    for i in range(len(dead_list)):
        for j in range(i + 1, len(dead_list)):
            r1, c1 = dead_list[i]
            r2, c2 = dead_list[j]
            assert abs(r1 - r2) >= 2 or abs(c1 - c2) >= 2, (
                f"Dead qubits {(r1, c1)} and {(r2, c2)} share a plaquette"
            )

    data_idx: Dict[Tuple[int, int], int] = {}
    coords: Dict[int, Tuple[float, float]] = {}
    q = 0
    for r in range(d):
        for c in range(d):
            data_idx[(r, c)] = q
            coords[q] = (float(r), float(c))
            q += 1

    stabs: List[Tuple[str, int, List[Tuple[int, int]]]] = []

    # 1. Healthy bulk plaquettes (steps 0..3)
    for r in range(d - 1):
        for c in range(d - 1):
            qs = [(r, c), (r, c + 1), (r + 1, c), (r + 1, c + 1)]
            kind = "Z" if (r + c) % 2 == 0 else "X"
            if any(pt in dead_set for pt in qs):
                continue
            anc = q
            q += 1
            coords[anc] = (r + 0.5, c + 0.5)
            if mode == "bad" and bad_scope == "patch":
                if kind == "Z":
                    sched = [(0, data_idx[(r, c)]), (1, data_idx[(r + 1, c)]),
                             (2, data_idx[(r, c + 1)]), (3, data_idx[(r + 1, c + 1)])]
                else:
                    sched = [(0, data_idx[(r, c)]), (1, data_idx[(r, c + 1)]),
                             (2, data_idx[(r + 1, c)]), (3, data_idx[(r + 1, c + 1)])]
            else:
                if kind == "Z":
                    sched = [(0, data_idx[(r, c)]), (1, data_idx[(r, c + 1)]),
                             (2, data_idx[(r + 1, c)]), (3, data_idx[(r + 1, c + 1)])]
                else:
                    sched = [(0, data_idx[(r, c)]), (1, data_idx[(r + 1, c)]),
                             (2, data_idx[(r, c + 1)]), (3, data_idx[(r + 1, c + 1)])]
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

    # 4. Merged weight-6 Z and X super-stabilizers for EACH dead qubit
    # Schedule all Z-supers first (collision-free across defects), then all X-supers!
    z_supers: List[Tuple[int, List[int]]] = []
    x_supers: List[Tuple[int, List[int]]] = []
    for r0, c0 in dead_list:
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
            z_order = [z0, z1, z2, z3, z4, z5]
            x_order = [x0, x1, x2, x3, x4, x5]
        else:
            z_order = [z1, z3, z5, z4, z2, z0]
            x_order = [x0, x1, x3, x2, x4, x5]

        z_supers.append((anc_z, z_order))
        x_supers.append((anc_x, x_order))

    # Pack Z-supers starting at step 4 (stagger only if two Z-supers touch a shared corner qubit)
    used_at_step: Dict[int, Set[int]] = {}
    cur_z_end = 4
    for anc_z, z_order in z_supers:
        # Find earliest base >= 4 where (base + i, dq) has no qubit collision
        base = 4
        while any(dq in used_at_step.get(base + i, set()) for i, dq in enumerate(z_order)):
            base += 1
        for i, dq in enumerate(z_order):
            used_at_step.setdefault(base + i, set()).add(dq)
        stabs.append(("Z", anc_z, [(base + i, dq) for i, dq in enumerate(z_order)]))
        cur_z_end = max(cur_z_end, base + len(z_order))

    # Pack X-supers strictly after all Z-supers complete (guarantees exact CSS commutation)
    for anc_x, x_order in x_supers:
        base = cur_z_end
        while any(dq in used_at_step.get(base + i, set()) for i, dq in enumerate(x_order)):
            base += 1
        for i, dq in enumerate(x_order):
            used_at_step.setdefault(base + i, set()).add(dq)
        stabs.append(("X", anc_x, [(base + i, dq) for i, dq in enumerate(x_order)]))

    live_data = [data_idx[(r, c)] for r in range(d) for c in range(d) if (r, c) not in dead_set]
    ancs = [s[1] for s in stabs]
    x_ancs = [s[1] for s in stabs if s[0] == "X"]
    max_step = max(step for _, _, sc in stabs for step, _ in sc)

    circ = stim.Circuit()
    for qi, (rr, cc) in coords.items():
        circ.append("QUBIT_COORDS", [qi], [cc, rr])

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

    # Logical observable along column 0 (Z_L) or row 0 (X_L) — completely avoids bulk dead qubits
    if basis == "Z":
        obs_qs = [data_idx[(r, 0)] for r in range(d)]
    else:
        obs_qs = [data_idx[(0, c)] for c in range(d)]
    circ.append("OBSERVABLE_INCLUDE", [stim.target_rec(data_rec[dq]) for dq in obs_qs], 0)
    return circ


def eval_surface_point(
    config: str,
    d: int,
    dead_qubits: List[Tuple[int, int]],
    p: float,
    mode: str,
    basis: str,
    scope: str,
    shots: int,
    seed: int,
) -> SurfacePoint:
    circ = build_multidrop_surface_code(d, d, p, dead_qubits, mode=mode, basis=basis, bad_scope=scope)
    dem = circ.detector_error_model(decompose_errors=True)
    d_eff = len(circ.shortest_graphlike_error())
    matcher = pymatching.Matching.from_detector_error_model(dem)
    sampler = circ.compile_detector_sampler(seed=seed)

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
    num_dead = 0 if mode == "healthy" else len(dead_qubits)
    return SurfacePoint(
        config=config,
        d=d,
        num_dead=num_dead,
        dead_qubits=[] if mode == "healthy" else list(dead_qubits),
        dropout_pct=round(100.0 * num_dead / (d * d), 2),
        rounds=d,
        basis=basis,
        scope=scope,
        mode=mode,
        p=p,
        d_eff=d_eff,
        shots=shots,
        failures=failures,
        ler=ler,
        stderr=stderr,
    )


def run_part_a_surface(base_shots: int, seed: int) -> Dict[str, object]:
    configs = [
        ("d5_1dead", 5, [(2, 2)]),
        ("d7_2dead", 7, [(2, 2), (4, 4)]),
        ("d9_2dead", 9, [(2, 2), (6, 6)]),
        ("d9_3dead", 9, [(2, 2), (4, 6), (6, 2)]),
    ]
    ps = [0.001, 0.002, 0.003, 0.005]

    print("=" * 102)
    print("  PART A.1: MULTI-DROPOUT SURFACE CODE EXACT CIRCUIT-LEVEL DISTANCES (d = 5, 7, 9)")
    print("=" * 102)
    print(f"{'Config':<10} | {'d':>2} | {'Dead':>4} | {'Drop%':>6} | {'Scope':>10} | {'Basis':>5} | {'Healthy d':>9} | {'Dead+GOOD d':>11} | {'Dead+BAD d':>10}")
    print("-" * 102)

    distances = []
    for cfg, d, dead_qs in configs:
        drop_pct = round(100.0 * len(dead_qs) / (d * d), 2)
        for scope in ("patch", "super_only"):
            for basis in ("Z", "X"):
                dh = len(build_multidrop_surface_code(d, d, 0.002, dead_qs, "healthy", basis, scope).shortest_graphlike_error())
                dg = len(build_multidrop_surface_code(d, d, 0.002, dead_qs, "good", basis, scope).shortest_graphlike_error())
                db = len(build_multidrop_surface_code(d, d, 0.002, dead_qs, "bad", basis, scope).shortest_graphlike_error())
                distances.append({
                    "config": cfg, "d": d, "num_dead": len(dead_qs),
                    "dead_qubits": [list(x) for x in dead_qs],
                    "dropout_pct": drop_pct, "scope": scope, "basis": basis,
                    "healthy_d_eff": dh, "good_d_eff": dg, "bad_d_eff": db,
                })
                print(f"{cfg:<10} | {d:>2} | {len(dead_qs):>4} | {drop_pct:>5.2f}% | {scope:>10} | {basis:>5} | {dh:>9} | {dg:>11} | {db:>10}")

    print("\n" + "=" * 108)
    print("  PART A.2: MULTI-DROPOUT MONTE CARLO LER (d = 5, 7, 9; Z-memory, d rounds, PyMatching)")
    print("=" * 108)
    print(f"{'Config':<10} | {'p':>7} | {'Shots':>8} | {'Healthy LER (d)':>19} | {'Dead+GOOD LER (d)':>21} | {'Dead+BAD LER (d)':>20} | {'BAD/GOOD':>9}")
    print("-" * 108)

    points: List[SurfacePoint] = []
    seed_ctr = seed
    for cfg, d, dead_qs in configs:
        for p in ps:
            # 100k–400k shots (higher at low p on d=7,9 for tight error bars)
            if p == 0.001 and d >= 7:
                shots = min(400_000, base_shots * 2)
            elif p == 0.002 and d == 9:
                shots = min(300_000, int(base_shots * 1.5))
            else:
                shots = base_shots
            row: Dict[str, SurfacePoint] = {}
            for mode in ("healthy", "good", "bad"):
                seed_ctr += 1
                sp = eval_surface_point(cfg, d, dead_qs, p, mode, "Z", "patch", shots, seed_ctr)
                points.append(sp)
                row[mode] = sp
            ratio = (row["bad"].ler / row["good"].ler) if row["good"].ler > 0 else float("inf")
            ratio_str = f"{ratio:>8.2f}x" if math.isfinite(ratio) else "     inf"
            print(
                f"{cfg:<10} | {p:>7.4f} | {shots:>8d} | "
                f"{row['healthy'].ler:>11.6f} (d={row['healthy'].d_eff:>2}) | "
                f"{row['good'].ler:>13.6f} (d={row['good'].d_eff:>2}) | "
                f"{row['bad'].ler:>12.6f} (d={row['bad'].d_eff:>2}) | "
                f"{ratio_str}"
            )

    return {
        "configs": [{"name": c, "d": d, "dead_qubits": [list(x) for x in dq], "dropout_pct": round(100.0 * len(dq) / (d * d), 2)} for c, d, dq in configs],
        "distances": distances,
        "ler_points": [pt.__dict__ for pt in points],
    }


# ==============================================================================
# PART B: IBM [[144, 12, 12]] GROSS BIVARIATE BICYCLE qLDPC CODE (`Stim`)
# ==============================================================================

def gf2_rref(mat: np.ndarray) -> Tuple[np.ndarray, List[int]]:
    """Reduced row echelon form over GF(2). Returns (rref_matrix, pivot_cols)."""
    M = (mat.copy() % 2).astype(np.uint8)
    rows, cols = M.shape
    pivots: List[int] = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = -1
        for i in range(r, rows):
            if M[i, c]:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        # Eliminate all other rows in column c
        mask = M[:, c] == 1
        mask[r] = False
        M[mask] ^= M[r]
        pivots.append(c)
        r += 1
    return M, pivots


def gf2_rank(mat: np.ndarray) -> int:
    _, pivs = gf2_rref(mat)
    return len(pivs)


def gf2_nullspace(mat: np.ndarray) -> np.ndarray:
    """Return basis vectors (rows) for ker(mat) over GF(2)."""
    R, pivs = gf2_rref(mat)
    cols = mat.shape[1]
    piv_set = set(pivs)
    free_cols = [c for c in range(cols) if c not in piv_set]
    basis = np.zeros((len(free_cols), cols), dtype=np.uint8)
    for idx, fc in enumerate(free_cols):
        basis[idx, fc] = 1
        for row_i, pc in enumerate(pivs):
            if R[row_i, fc]:
                basis[idx, pc] = 1
    return basis


def css_logical_basis(hx: np.ndarray, hz: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Compute conjugate logical Z_L and X_L operator bases (k x n) satisfying:
       hx @ Z_L.T = 0, hz @ X_L.T = 0, X_L @ Z_L.T = I_k (mod 2).
    """
    n = hx.shape[1]
    # ker(hx) contains both rowspace(hz) and logical Z operators
    ker_hx = gf2_nullspace(hx)
    # Extract vectors in ker(hx) independent of rowspace(hz)
    hz_rref, hz_pivs = gf2_rref(hz)
    basis_z_rows: List[np.ndarray] = []
    cur = hz_rref[: len(hz_pivs)].copy()
    for v in ker_hx:
        cand = np.vstack([cur, v]) if len(cur) > 0 else v.reshape(1, n)
        if gf2_rank(cand) > len(cur):
            basis_z_rows.append(v.copy())
            cur = cand
    zl = np.array(basis_z_rows, dtype=np.uint8)

    ker_hz = gf2_nullspace(hz)
    hx_rref, hx_pivs = gf2_rref(hx)
    basis_x_rows: List[np.ndarray] = []
    cur_x = hx_rref[: len(hx_pivs)].copy()
    for v in ker_hz:
        cand = np.vstack([cur_x, v]) if len(cur_x) > 0 else v.reshape(1, n)
        if gf2_rank(cand) > len(cur_x):
            basis_x_rows.append(v.copy())
            cur_x = cand
    xl = np.array(basis_x_rows, dtype=np.uint8)

    k = zl.shape[0]
    assert xl.shape[0] == k, f"Logical count mismatch: {xl.shape[0]} vs {k}"
    # Pair xl with zl via inverse of (xl @ zl.T mod 2) so xl_paired @ zl.T = I_k
    comm = (xl @ zl.T) % 2
    aug = np.hstack([comm, np.eye(k, dtype=np.uint8)])
    aug_rref, pivs = gf2_rref(aug)
    assert len(pivs) == k, "Logical commutation matrix is singular"
    inv_comm = aug_rref[:, k:]
    xl_paired = (inv_comm @ xl) % 2

    assert np.all((hx @ zl.T) % 2 == 0)
    assert np.all((hz @ xl_paired.T) % 2 == 0)
    assert np.array_equal((xl_paired @ zl.T) % 2, np.eye(k, dtype=np.uint8))
    return xl_paired, zl


def build_gross_matrices() -> Dict[str, object]:
    """Construct the exact IBM [[144, 12, 12]] Gross Bivariate Bicycle code on Z_6 x Z_12."""
    ell, m = 6, 12
    lm = ell * m  # 72

    def shift_mat(size: int, power: int) -> np.ndarray:
        M = np.zeros((size, size), dtype=np.uint8)
        for i in range(size):
            M[i, (i + power) % size] = 1
        return M

    I_ell = np.eye(ell, dtype=np.uint8)
    I_m = np.eye(m, dtype=np.uint8)
    x = np.kron(shift_mat(ell, 1), I_m)
    y = np.kron(I_ell, shift_mat(m, 1))

    x2 = (x @ x) % 2
    x3 = (x2 @ x) % 2
    y2 = (y @ y) % 2
    y3 = (y2 @ y) % 2

    # Monomial components (for explicit ordered L/R CNOT scheduling!)
    A_terms = [x3, y, y2]      # A = x^3 + y + y^2
    B_terms = [y3, x, x2]      # B = y^3 + x + x^2

    A = (A_terms[0] + A_terms[1] + A_terms[2]) % 2
    B = (B_terms[0] + B_terms[1] + B_terms[2]) % 2

    hx = np.hstack([A, B])         # 72 x 144
    hz = np.hstack([B.T, A.T])     # 72 x 144

    # Algebraic checks
    comm_zero = bool(np.all((hx @ hz.T) % 2 == 0))
    rank_hx = gf2_rank(hx)
    rank_hz = gf2_rank(hz)
    n = 2 * lm
    k = n - rank_hx - rank_hz
    assert comm_zero and rank_hx == 66 and rank_hz == 66 and k == 12

    xl, zl = css_logical_basis(hx, hz)
    return {
        "ell": ell, "m": m, "n": n, "k": k,
        "rank_hx": rank_hx, "rank_hz": rank_hz, "css_commutes": comm_zero,
        "A_terms": A_terms, "B_terms": B_terms,
        "hx": hx, "hz": hz, "xl": xl, "zl": zl,
    }


def build_gross_dead_qubit_code(gross: Dict[str, object], dead_q: int = 0) -> Dict[str, object]:
    """Perform dead-qubit super-stabilizer surgery on Gross [[144,12,12]] removing `dead_q`.
    Merges the 3 X-checks touching `dead_q` into 2 weight-10 X super-stabilizers, and
    the 3 Z-checks touching `dead_q` into 2 weight-10 Z super-stabilizers.
    """
    hx_orig: np.ndarray = gross["hx"]
    hz_orig: np.ndarray = gross["hz"]
    n_orig = hx_orig.shape[1]
    keep_cols = [j for j in range(n_orig) if j != dead_q]

    def merge_checks(H: np.ndarray) -> Tuple[np.ndarray, List[Tuple[int, int]]]:
        touching = [i for i in range(H.shape[0]) if H[i, dead_q] == 1]
        assert len(touching) == 3, f"Expected weight-3 column on Gross code, got {len(touching)}"
        healthy_rows = [i for i in range(H.shape[0]) if H[i, dead_q] == 0]
        rows = [H[i, keep_cols] for i in healthy_rows]
        merged_pairs = [(touching[0], touching[1]), (touching[0], touching[2])]
        for r1, r2 in merged_pairs:
            rows.append((H[r1, keep_cols] ^ H[r2, keep_cols]))
        return np.array(rows, dtype=np.uint8), merged_pairs

    hx_new, x_merged = merge_checks(hx_orig)
    hz_new, z_merged = merge_checks(hz_orig)

    assert np.all((hx_new @ hz_new.T) % 2 == 0), "Surgery broke CSS commutation!"
    rx = gf2_rank(hx_new)
    rz = gf2_rank(hz_new)
    n_new = len(keep_cols)
    k_new = n_new - rx - rz
    xl_new, zl_new = css_logical_basis(hx_new, hz_new)

    return {
        "dead_q": dead_q,
        "keep_cols": keep_cols,
        "n": n_new,
        "k": k_new,
        "rank_hx": rx,
        "rank_hz": rz,
        "css_commutes": True,
        "hx": hx_new,
        "hz": hz_new,
        "xl": xl_new,
        "zl": zl_new,
        "x_merged_pairs": x_merged,
        "z_merged_pairs": z_merged,
        "healthy_x_count": hx_new.shape[0] - 2,
        "healthy_z_count": hz_new.shape[0] - 2,
    }


def schedule_gross_check_qubits(
    support_cols: List[int],
    is_left_fn,
    order_mode: str,
) -> List[int]:
    """Order the data qubits of a Gross check (weight-6 or merged weight-10):
      - 'good': L/R-interleaved (L0, R0, L1, R1, L2, R2, ...), splitting mid-cycle
        ancilla hook errors symmetrically across L and R blocks!
      - 'bad' : block-grouped (all L qubits first, then all R qubits), concentrating
        a single mid-cycle ancilla hook into a pure-L or pure-R polynomial burst!
    """
    left_qs = sorted([q for q in support_cols if is_left_fn(q)])
    right_qs = sorted([q for q in support_cols if not is_left_fn(q)])
    if order_mode == "good":
        out: List[int] = []
        for i in range(max(len(left_qs), len(right_qs))):
            if i < len(left_qs):
                out.append(left_qs[i])
            if i < len(right_qs):
                out.append(right_qs[i])
        return out
    else:
        return left_qs + right_qs


def build_gross_stim_circuit(
    hx: np.ndarray,
    hz: np.ndarray,
    zl: np.ndarray,
    rounds: int,
    p: float,
    order_mode: str,
    left_boundary: int,
) -> stim.Circuit:
    """Build exact circuit-level noisy Z-memory Stim circuit for Healthy or Dead-Surgery Gross code.
    Uses greedy collision-free edge coloring per CNOT layer within Z-phase and X-phase so
    every round is 100% deterministic CSS-commuting while faithfully preserving each check's
    exact ordered CNOT sequence (`order_mode='good'` L/R-interleaved vs `'bad'` L-then-R block-grouped).
    """
    assert order_mode in ("good", "bad")
    n_data = hx.shape[1]
    n_x = hx.shape[0]
    n_z = hz.shape[0]
    k_log = zl.shape[0]

    data_qs = list(range(n_data))
    z_ancs = [n_data + i for i in range(n_z)]
    x_ancs = [n_data + n_z + i for i in range(n_x)]
    all_ancs = z_ancs + x_ancs
    is_left = lambda q: q < left_boundary

    # Ordered data-qubit sequence for every Z-check and X-check
    z_orders = [
        schedule_gross_check_qubits(list(np.flatnonzero(hz[i])), is_left, order_mode)
        for i in range(n_z)
    ]
    x_orders = [
        schedule_gross_check_qubits(list(np.flatnonzero(hx[i])), is_left, order_mode)
        for i in range(n_x)
    ]

    # Pack each check's ordered CNOTs into collision-free parallel layers while STRICTLY
    # respecting each check's exact CNOT ordering (preserving hook-error propagation!).
    def pack_ordered_phase(anc_list: List[int], orders: List[List[int]]) -> List[List[Tuple[int, int]]]:
        ptrs = [0] * len(anc_list)
        layers: List[List[Tuple[int, int]]] = []
        while any(ptrs[i] < len(orders[i]) for i in range(len(anc_list))):
            used_data: Set[int] = set()
            layer: List[Tuple[int, int]] = []
            for i, anc in enumerate(anc_list):
                if ptrs[i] < len(orders[i]):
                    dq = orders[i][ptrs[i]]
                    if dq not in used_data:
                        used_data.add(dq)
                        layer.append((anc, dq))
                        ptrs[i] += 1
            layers.append(layer)
        return layers

    z_layers = pack_ordered_phase(z_ancs, z_orders)
    x_layers = pack_ordered_phase(x_ancs, x_orders)

    circ = stim.Circuit()
    circ.append("R", data_qs)
    circ.append("R", all_ancs)
    circ.append("TICK")

    num_a = len(all_ancs)  # z_ancs first, then x_ancs
    for rd in range(rounds):
        circ.append("H", x_ancs)
        if p > 0:
            circ.append("DEPOLARIZE1", x_ancs, p)
        circ.append("TICK")

        # Z-check extraction phase: CX(data, z_anc)
        for layer in z_layers:
            pairs: List[int] = []
            for anc, dq in layer:
                pairs.extend([dq, anc])
            circ.append("CX", pairs)
            if p > 0:
                circ.append("DEPOLARIZE2", pairs, p)
            circ.append("TICK")

        # X-check extraction phase: CX(x_anc, data)
        for layer in x_layers:
            pairs = []
            for anc, dq in layer:
                pairs.extend([anc, dq])
            circ.append("CX", pairs)
            if p > 0:
                circ.append("DEPOLARIZE2", pairs, p)
            circ.append("TICK")

        circ.append("H", x_ancs)
        if p > 0:
            circ.append("DEPOLARIZE1", x_ancs, p)
        circ.append("TICK")

        if p > 0:
            circ.append("X_ERROR", all_ancs, p)
        circ.append("MR", all_ancs)
        if p > 0:
            circ.append("X_ERROR", all_ancs, p)

        # Z-memory detectors: Z-ancillas detect X-errors (including all X-ancilla
        # mid-cycle hook errors propagated during the X-check extraction phase!).
        for i in range(n_z):
            rec_now = -(num_a - i)
            if rd == 0:
                circ.append("DETECTOR", [stim.target_rec(rec_now)])
            else:
                circ.append("DETECTOR", [stim.target_rec(rec_now), stim.target_rec(rec_now - num_a)])
        circ.append("TICK")

    # Final Z-basis transversal data readout
    if p > 0:
        circ.append("X_ERROR", data_qs, p)
    circ.append("M", data_qs)

    # Final Z-check comparison detectors
    for i in range(n_z):
        targs = [stim.target_rec(-(n_data + num_a - i))]
        for dq in np.flatnonzero(hz[i]):
            targs.append(stim.target_rec(-(n_data - int(dq))))
        circ.append("DETECTOR", targs)

    # Include ALL k logical Z observables
    for ell_i in range(k_log):
        obs_targs = [stim.target_rec(-(n_data - int(dq))) for dq in np.flatnonzero(zl[ell_i])]
        circ.append("OBSERVABLE_INCLUDE", obs_targs, ell_i)

    return circ


def analyze_gross_dem_and_hooks(
    hx: np.ndarray,
    hz: np.ndarray,
    zl: np.ndarray,
    order_mode: str,
    left_boundary: int,
    circ: stim.Circuit,
) -> Dict[str, object]:
    """Analyze exact Stim DEM fault-mechanism hyperedge spectrum AND explicit mid-cycle
    ancilla hook-error propagation across all checks (weight-6 & weight-10).
    """
    dem = circ.detector_error_model(flatten_loops=True)
    deg_counts: Counter[int] = Counter()
    obs_flip_faults = 0
    total_mechanisms = 0
    max_deg = 0
    for inst in dem:
        if inst.type == "error":
            total_mechanisms += 1
            targs = inst.targets_copy()
            d_cnt = sum(1 for t in targs if t.is_relative_detector_id())
            o_cnt = sum(1 for t in targs if t.is_logical_observable_id())
            deg_counts[d_cnt] += 1
            if d_cnt > max_deg:
                max_deg = d_cnt
            if o_cnt > 0:
                obs_flip_faults += 1

    # Explicit hook-error propagation audit on X-checks (mid-cycle X-ancilla faults
    # propagate X-errors onto remaining data qubits, triggering Z-check detectors!)
    is_left = lambda q: q < left_boundary
    pure_block_hooks_w3plus = 0
    max_single_block_hook = 0
    for i in range(hx.shape[0]):
        seq = schedule_gross_check_qubits(list(np.flatnonzero(hx[i])), is_left, order_mode)
        for cut in range(1, len(seq)):
            rem = seq[cut:]
            pre = seq[:cut]
            eff = rem if len(rem) <= len(pre) else pre
            if len(eff) >= 2:
                l_cnt = sum(1 for q in eff if is_left(q))
                r_cnt = len(eff) - l_cnt
                max_blk = max(l_cnt, r_cnt)
                if max_blk > max_single_block_hook:
                    max_single_block_hook = max_blk
                if (l_cnt == 0 or r_cnt == 0) and len(eff) >= 3:
                    pure_block_hooks_w3plus += 1

    # Bounded circuit-level undetectable logical error search on 2-round memory circuit
    circ2 = build_gross_stim_circuit(hx, hz, zl, rounds=2, p=0.002, order_mode=order_mode, left_boundary=left_boundary)
    d_circ_upper: Optional[int] = None
    for max_edge_deg in (6, 12):
        try:
            errs = circ2.search_for_undetectable_logical_errors(
                dont_explore_detection_event_sets_with_size_above=4,
                dont_explore_edges_with_degree_above=max_edge_deg,
                dont_explore_edges_increasing_symptom_degree=True,
                canonicalize_circuit_errors=True,
            )
            d_circ_upper = len(errs)
            break
        except ValueError:
            continue

    return {
        "num_detectors": circ.num_detectors,
        "num_observables": circ.num_observables,
        "dem_total_mechanisms": total_mechanisms,
        "dem_obs_flipping_mechanisms": obs_flip_faults,
        "dem_max_hyperedge_degree": max_deg,
        "dem_high_deg_ge4_mechanisms": sum(v for k, v in deg_counts.items() if k >= 4),
        "dem_high_deg_ge6_mechanisms": sum(v for k, v in deg_counts.items() if k >= 6),
        "dem_degree_histogram": {str(k): int(v) for k, v in sorted(deg_counts.items())},
        "x_check_pure_block_hooks_w3plus": pure_block_hooks_w3plus,
        "x_check_max_single_block_hook_weight": max_single_block_hook,
        "stim_search_d_circ_upper_bound": d_circ_upper,
    }


class SparseMinSumBPDecoder:
    """Fast scipy.sparse vectorized normalized Min-Sum Belief Propagation decoder over Stim DEM."""

    def __init__(self, dem: stim.DetectorErrorModel, max_iter: int = 30, scale: float = 0.625) -> None:
        self.max_iter = max_iter
        self.scale = scale
        self.n_det = dem.num_detectors
        self.n_obs = dem.num_observables

        probs: List[float] = []
        ed_d: List[int] = []
        ed_e: List[int] = []
        obs_r: List[int] = []
        obs_c: List[int] = []
        e_idx = 0
        for inst in dem.flattened():
            if inst.type == "error":
                pr = float(inst.args_copy()[0])
                if pr <= 0.0 or pr >= 0.5:
                    continue
                ds = [t.val for t in inst.targets_copy() if t.is_relative_detector_id()]
                if not ds:
                    continue
                probs.append(pr)
                for d in ds:
                    ed_d.append(d)
                    ed_e.append(e_idx)
                for t in inst.targets_copy():
                    if t.is_logical_observable_id():
                        obs_r.append(t.val)
                        obs_c.append(e_idx)
                e_idx += 1

        self.n_err = len(probs)
        self.prior = np.log((1.0 - np.array(probs, dtype=np.float64)) / np.array(probs, dtype=np.float64))
        self.edge_det = np.array(ed_d, dtype=np.int32)
        self.edge_err = np.array(ed_e, dtype=np.int32)
        self.E = len(self.edge_det)

        self.E2V = sparse.csr_matrix(
            (np.ones(self.E, dtype=np.float64), (self.edge_err, np.arange(self.E))),
            shape=(self.n_err, self.E),
        )
        self.H_csr = sparse.csr_matrix(
            (np.ones(self.E, dtype=np.int32), (self.edge_det, self.edge_err)),
            shape=(self.n_det, self.n_err),
        )
        self.O_mat = sparse.csr_matrix(
            (np.ones(len(obs_r), dtype=np.int32), (obs_r, obs_c)),
            shape=(self.n_obs, self.n_err),
        )

        det_e: List[List[int]] = [[] for _ in range(self.n_det)]
        for eid, d in enumerate(self.edge_det):
            det_e[d].append(eid)
        deg_map: Dict[int, List[Tuple[int, List[int]]]] = {}
        for d, lst in enumerate(det_e):
            if lst:
                deg_map.setdefault(len(lst), []).append((d, lst))
        self.deg_blocks = [
            (
                deg,
                np.array([x[0] for x in items], dtype=np.int32),
                np.array([x[1] for x in items], dtype=np.int32),
            )
            for deg, items in deg_map.items()
        ]

    def decode_batch(self, syndromes: np.ndarray) -> Tuple[np.ndarray, int]:
        B = syndromes.shape[0]
        syn_sign = np.where(syndromes, -1.0, 1.0)
        v2c = np.broadcast_to(self.prior[self.edge_err][None, :], (B, self.E)).copy()
        active = np.ones(B, dtype=bool)
        est = np.zeros((B, self.n_err), dtype=np.uint8)
        conv = np.zeros(B, dtype=bool)

        zero_syn = ~np.any(syndromes, axis=1)
        conv[zero_syn] = True
        active[zero_syn] = False

        for _ in range(self.max_iter):
            act = np.flatnonzero(active)
            if len(act) == 0:
                break
            v2c_a = v2c[act]
            c2v_a = np.empty_like(v2c_a)
            for deg, d_arr, e_mat in self.deg_blocks:
                msgs = v2c_a[:, e_mat]
                signs = np.where(msgs < 0.0, -1.0, 1.0)
                abs_m = np.abs(msgs)
                tot_sign = syn_sign[act][:, d_arr] * np.prod(signs, axis=2)
                out_sign = tot_sign[:, :, None] * signs
                if deg == 1:
                    out_mag = np.full_like(abs_m, 20.0)
                else:
                    pi = np.argpartition(abs_m, 1, axis=2)
                    m1 = np.take_along_axis(abs_m, pi[:, :, 0:1], axis=2)
                    m2 = np.take_along_axis(abs_m, pi[:, :, 1:2], axis=2)
                    out_mag = np.where(abs_m == m1, m2, m1)
                c2v_a[:, e_mat] = self.scale * out_sign * out_mag

            post = (self.E2V @ c2v_a.T).T + self.prior[None, :]
            v2c[act] = post[:, self.edge_err] - c2v_a
            hard = (post < 0.0).astype(np.int32)
            est[act] = hard.astype(np.uint8)
            syn_hat = ((self.H_csr @ hard.T).T) & 1
            ok = np.all(syn_hat == syndromes[act], axis=1)
            conv[act[ok]] = True
            active[act[ok]] = False

        pred_obs = ((self.O_mat @ est.T).T) & 1
        return pred_obs.astype(np.uint8), int(np.sum(conv))


def run_part_b_gross(gross_shots: int, seed: int) -> Dict[str, object]:
    print("\n" + "=" * 102)
    print("  PART B.1: IBM [[144, 12, 12]] GROSS qLDPC CODE — ALGEBRAIC & SURGERY VERIFICATION")
    print("=" * 102)

    gross = build_gross_matrices()
    dead_gross = build_gross_dead_qubit_code(gross, dead_q=0)
    print(
        f"  Healthy Gross Code: n={gross['n']}, k={gross['k']}, "
        f"rank(H_X)={gross['rank_hx']}, rank(H_Z)={gross['rank_hz']}, "
        f"H_X H_Z^T = 0: {gross['css_commutes']}"
    )
    print(
        f"  1-Dead-Qubit Gross Surgery (remove q0): n={dead_gross['n']}, k={dead_gross['k']}, "
        f"rank(H_X')={dead_gross['rank_hx']}, rank(H_Z')={dead_gross['rank_hz']}, "
        f"H_X' H_Z'^T = 0: {dead_gross['css_commutes']} (2 weight-10 X-supers + 2 weight-10 Z-supers)"
    )

    # Structural & DEM hook-error analysis across all 4 variants (rounds=4 for compact exact DEM)
    variants = [
        ("healthy_good_interleaved", gross["hx"], gross["hz"], gross["zl"], "good", 72),
        ("healthy_bad_blockgrouped", gross["hx"], gross["hz"], gross["zl"], "bad", 72),
        ("dead1_good_interleaved", dead_gross["hx"], dead_gross["hz"], dead_gross["zl"], "good", 71),
        ("dead1_bad_blockgrouped", dead_gross["hx"], dead_gross["hz"], dead_gross["zl"], "bad", 71),
    ]

    print("\n" + "=" * 102)
    print("  PART B.2: GROSS qLDPC CIRCUIT-LEVEL DEM & HOOK-ERROR PROPAGATION AUDIT (rounds=4, p=0.002)")
    print("=" * 102)
    print(f"{'Variant':<26} | {'Dets':>5} | {'Obs':>3} | {'DEM Mechs':>9} | {'Deg>=6':>7} | {'MaxDeg':>6} | {'PureBlk W>=3 Hooks':>18} | {'d_circ UB':>9}")
    print("-" * 102)

    structural = {}
    for name, hx, hz, zl, order_mode, lbound in variants:
        circ = build_gross_stim_circuit(hx, hz, zl, rounds=4, p=0.002, order_mode=order_mode, left_boundary=lbound)
        info = analyze_gross_dem_and_hooks(hx, hz, zl, order_mode, lbound, circ)
        structural[name] = info
        dub_str = str(info["stim_search_d_circ_upper_bound"]) if info["stim_search_d_circ_upper_bound"] is not None else "N/A"
        print(
            f"{name:<26} | {info['num_detectors']:>5} | {info['num_observables']:>3} | "
            f"{info['dem_total_mechanisms']:>9} | {info['dem_high_deg_ge6_mechanisms']:>7} | "
            f"{info['dem_max_hyperedge_degree']:>6} | {info['x_check_pure_block_hooks_w3plus']:>18} | "
            f"{dub_str:>9}"
        )

    # Real noisy Stim memory simulation + Sparse Min-Sum BP decoding across p in {0.001, 0.002, 0.003, 0.005}
    ps = [0.001, 0.002, 0.003, 0.005]
    rounds_sim = 4
    print("\n" + "=" * 108)
    print(f"  PART B.3: GROSS qLDPC NOISY STIM MEMORY + SPARSE MIN-SUM BP DECODING ({rounds_sim} rounds, {gross_shots} shots/pt)")
    print("=" * 108)
    print(f"{'Variant':<26} | {'p':>7} | {'Shots':>6} | {'BP Conv%':>8} | {'Block LER':>10} | {'Per-Qubit LER':>13} | {'Failures':>8}")
    print("-" * 108)

    sim_points = []
    seed_ctr = seed + 50_000
    for name, hx, hz, zl, order_mode, lbound in variants:
        for p in ps:
            seed_ctr += 1
            circ = build_gross_stim_circuit(hx, hz, zl, rounds=rounds_sim, p=p, order_mode=order_mode, left_boundary=lbound)
            dem = circ.detector_error_model(flatten_loops=True)
            decoder = SparseMinSumBPDecoder(dem, max_iter=30, scale=0.625)
            sampler = circ.compile_detector_sampler(seed=seed_ctr)

            block_fail = 0
            qubit_fail = 0
            total_conv = 0
            remaining = gross_shots
            while remaining > 0:
                batch = min(remaining, 1000)
                dets, obs = sampler.sample(batch, separate_observables=True)
                preds, conv = decoder.decode_batch(dets.astype(np.uint8))
                diff = (preds != obs.astype(np.uint8))
                block_fail += int(np.sum(np.any(diff, axis=1)))
                qubit_fail += int(np.sum(diff))
                total_conv += conv
                remaining -= batch

            k_obs = zl.shape[0]
            block_ler = block_fail / gross_shots
            per_q_ler = qubit_fail / (gross_shots * k_obs)
            conv_pct = 100.0 * total_conv / gross_shots
            print(
                f"{name:<26} | {p:>7.4f} | {gross_shots:>6d} | {conv_pct:>7.2f}% | "
                f"{block_ler:>10.6f} | {per_q_ler:>13.6f} | {block_fail:>8d}"
            )
            sim_points.append({
                "variant": name,
                "order_mode": order_mode,
                "n_data": int(hx.shape[1]),
                "k_logical": int(k_obs),
                "rounds": rounds_sim,
                "p": p,
                "shots": gross_shots,
                "bp_converged_pct": round(conv_pct, 2),
                "block_failures": block_fail,
                "block_ler": block_ler,
                "per_logical_qubit_ler": per_q_ler,
                "block_stderr": math.sqrt(block_ler * (1.0 - block_ler) / gross_shots),
            })

    return {
        "algebraic_verification": {
            "healthy_gross": {
                "ell": 6, "m": 12, "n": gross["n"], "k": gross["k"],
                "nominal_d": 12,
                "rank_hx": gross["rank_hx"], "rank_hz": gross["rank_hz"],
                "hx_hz_t_zero_mod2": gross["css_commutes"],
                "A_poly": "x^3 + y + y^2", "B_poly": "y^3 + x + x^2",
            },
            "dead1_gross_surgery": {
                "dead_qubit": dead_gross["dead_q"],
                "n": dead_gross["n"], "k": dead_gross["k"],
                "rank_hx": dead_gross["rank_hx"], "rank_hz": dead_gross["rank_hz"],
                "hx_hz_t_zero_mod2": dead_gross["css_commutes"],
                "healthy_x_checks": dead_gross["healthy_x_count"],
                "healthy_z_checks": dead_gross["healthy_z_count"],
                "merged_weight10_x_checks": 2,
                "merged_weight10_z_checks": 2,
            },
        },
        "dem_and_hook_analysis": structural,
        "bp_memory_simulation": sim_points,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Multi-Dropout Surface Codes (d=5,7,9) + IBM Gross [[144,12,12]] Stim Benchmark")
    parser.add_argument("--surface-shots", type=int, default=200_000)
    parser.add_argument("--gross-shots", type=int, default=4_000)
    parser.add_argument("--seed", type=int, default=20261218)
    parser.add_argument("--json-out", default=str(RESULTS_DIR / "qec_multidrop_gross.json"))
    args = parser.parse_args()

    t0 = time.perf_counter()
    part_a = run_part_a_surface(args.surface_shots, args.seed)
    part_b = run_part_b_gross(args.gross_shots, args.seed)
    elapsed = round(time.perf_counter() - t0, 2)
    print(f"\nCompleted Experiment 3 Extended (Surface d=5,7,9 + Gross [[144,12,12]]) in {elapsed:.2f}s.")

    payload = {
        "experiment": "Experiment 3 Extended — Multi-Dropout Surface Codes (d=5,7,9) & IBM [[144,12,12]] Gross qLDPC",
        "stim_version": stim.__version__,
        "pymatching_version": pymatching.__version__,
        "elapsed_sec": elapsed,
        "part_a_multidrop_surface": part_a,
        "part_b_gross_qldpc": part_b,
    }
    out_path = args.json_out
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved JSON results to {out_path}")


if __name__ == "__main__":
    main()
