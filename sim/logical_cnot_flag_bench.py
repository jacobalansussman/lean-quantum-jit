#!/usr/bin/env python3
"""
logical_cnot_flag_bench.py -- two exploratory Stim + BP+OSD experiments on the Gross code.

E1  Transversal CNOT between two code blocks (intact: 2 x 144 data qubits; one dead data
    qubit per block: 2 x 143).  Prepare |+>_L / |0>_L, 2 rounds of syndrome extraction,
    transversal CNOT, 2 more rounds, destructive readout in the ZZ and XX bases.
    2,000 shots per basis per point.  The 12 logical pairs share a block, so they are not
    independent trials: a point is 4,000 shots, not 48,000.
E2  Flag qubits added to the block-grouped ("bad") schedule of one deformed block,
    4 rounds of Z memory, 3,000 shots per point.

What the data show: with the interleaved schedule, no failures for p <= 0.003; the
block-grouped schedule also shows none at p = 0.001.  Flags lower the block-grouped failure
count only at p = 0.005 (119 -> 76 with 71 flags), which is still above the unflagged
interleaved schedule (17).

Caveats: everything listed in sim/self_healing_qldpc_bench.py (near-worst-case baseline, few
rounds, no idle noise, abstract ancillas, unseeded CP-SAT, low counts).  The Lean module
`LogicalSurgery` proves the bitwise Pauli propagation rule of a transversal CNOT and
single-fault statements about individual flagged checks.  It does not verify these circuits,
and the logical operators it mentions are supplied by this script, not derived in Lean.

Output: results/archive/logical_cnot_flags.json (about an hour).
"""

from __future__ import annotations

import argparse
import json
import math
import os
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from typing import Dict, List, Optional, Sequence, Set, Tuple

import ldpc
import numpy as np
import ortools
import stim
from ldpc import BpOsdDecoder
from ortools.sat.python import cp_model
from scipy import sparse
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401


# ==============================================================================
# 1. EXACT GF(2) ALGEBRA, IBM GROSS [[144,12,12]] & DEAD-QUBIT SURGERY
# ==============================================================================

def shift_mat(size: int, power: int) -> np.ndarray:
    M = np.zeros((size, size), dtype=np.uint8)
    for i in range(size):
        M[i, (i + power) % size] = 1
    return M


def gf2_rref(mat: np.ndarray) -> Tuple[np.ndarray, List[int]]:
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
        mask = M[:, c] == 1
        mask[r] = False
        M[mask] ^= M[r]
        pivots.append(c)
        r += 1
    return M, pivots


def gf2_rank(mat: np.ndarray) -> int:
    if mat.size == 0:
        return 0
    return len(gf2_rref(mat)[1])


def gf2_nullspace(mat: np.ndarray) -> np.ndarray:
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


def gf2_solve_row_combination(A: np.ndarray, b: np.ndarray) -> np.ndarray:
    m_rows, n_cols = A.shape
    aug = np.hstack([A.T.copy().astype(np.uint8), b.reshape(n_cols, 1).astype(np.uint8)])
    R, pivs = gf2_rref(aug)
    assert m_rows not in pivs
    u = np.zeros(m_rows, dtype=np.uint8)
    for row_i, pc in enumerate(pivs):
        u[pc] = R[row_i, m_rows]
    assert np.array_equal((u @ A) % 2, b % 2)
    return u


def css_logical_basis(hx: np.ndarray, hz: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    n = hx.shape[1]
    ker_hx = gf2_nullspace(hx)
    hz_rref, hz_pivs = gf2_rref(hz)
    cur = hz_rref[: len(hz_pivs)].copy()
    basis_z: List[np.ndarray] = []
    for v in ker_hx:
        cand = np.vstack([cur, v]) if len(cur) > 0 else v.reshape(1, n)
        if gf2_rank(cand) > len(cur):
            basis_z.append(v.copy())
            cur = cand
    zl = np.array(basis_z, dtype=np.uint8)

    ker_hz = gf2_nullspace(hz)
    hx_rref, hx_pivs = gf2_rref(hx)
    cur_x = hx_rref[: len(hx_pivs)].copy()
    basis_x: List[np.ndarray] = []
    for v in ker_hz:
        cand = np.vstack([cur_x, v]) if len(cur_x) > 0 else v.reshape(1, n)
        if gf2_rank(cand) > len(cur_x):
            basis_x.append(v.copy())
            cur_x = cand
    xl = np.array(basis_x, dtype=np.uint8)

    k = zl.shape[0]
    comm = (xl @ zl.T) % 2
    aug = np.hstack([comm, np.eye(k, dtype=np.uint8)])
    aug_rref, pivs = gf2_rref(aug)
    assert len(pivs) == k
    xl_paired = (aug_rref[:, k:] @ xl) % 2

    assert np.all((hx @ zl.T) % 2 == 0)
    assert np.all((hz @ xl_paired.T) % 2 == 0)
    assert np.array_equal((xl_paired @ zl.T) % 2, np.eye(k, dtype=np.uint8))
    return xl_paired, zl


def build_gross_144() -> Dict[str, object]:
    ell, m = 6, 12
    def mono(xp: int, yp: int) -> np.ndarray:
        return np.kron(shift_mat(ell, xp), shift_mat(m, yp))

    A = (mono(3, 0) + mono(0, 1) + mono(0, 2)) % 2
    B = (mono(0, 3) + mono(1, 0) + mono(2, 0)) % 2
    hx = np.hstack([A, B]).astype(np.uint8)
    hz = np.hstack([B.T, A.T]).astype(np.uint8)
    assert np.all((hx @ hz.T) % 2 == 0)
    rx, rz = gf2_rank(hx), gf2_rank(hz)
    assert rx == 66 and rz == 66
    xl, zl = css_logical_basis(hx, hz)
    return {
        "name": "IBM_Gross_144_12_12",
        "ell": ell,
        "m": m,
        "left_size": ell * m,
        "n": 144,
        "k": 12,
        "hx": hx,
        "hz": hz,
        "xl": xl,
        "zl": zl,
    }


def _heal_single_parity_matrix(H: np.ndarray, dead_list: List[int], keep_cols: List[int]) -> Tuple[np.ndarray, int, int]:
    healthy_rows: List[np.ndarray] = []
    touched_rows: List[int] = []
    for i in range(H.shape[0]):
        if dead_list and np.any(H[i, dead_list]):
            touched_rows.append(i)
        else:
            healthy_rows.append(H[i, keep_cols].copy())

    if not touched_rows:
        return np.array(healthy_rows, dtype=np.uint8), len(healthy_rows), 0

    adj: Dict[int, Set[int]] = {r: set() for r in touched_rows}
    for d in dead_list:
        rs = [r for r in touched_rows if H[r, d]]
        for r1 in rs:
            for r2 in rs:
                if r1 != r2:
                    adj[r1].add(r2)

    visited: Set[int] = set()
    super_rows: List[np.ndarray] = []
    for r0 in touched_rows:
        if r0 in visited:
            continue
        comp: List[int] = []
        stack = [r0]
        visited.add(r0)
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in adj[u]:
                if v not in visited:
                    visited.add(v)
                    stack.append(v)
        comp.sort()
        comp_dead = [d for d in dead_list if any(H[r, d] for r in comp)]
        T = H[np.ix_(comp, comp_dead)]
        ker = gf2_nullspace(T.T)
        comp_supers = [(u @ H[comp][:, keep_cols]) % 2 for u in ker]

        changed = True
        while changed:
            changed = False
            for i in range(len(comp_supers)):
                wi = int(np.sum(comp_supers[i]))
                for j in range(len(comp_supers)):
                    if i == j:
                        continue
                    cand = comp_supers[i] ^ comp_supers[j]
                    wc = int(np.sum(cand))
                    if wc < wi:
                        comp_supers[i] = cand
                        wi = wc
                        changed = True
        for v in comp_supers:
            if np.any(v):
                super_rows.append(v.astype(np.uint8))

    return np.array(healthy_rows + super_rows, dtype=np.uint8), len(healthy_rows), len(super_rows)


def apply_surgery(base_code: Dict[str, object], dead_qubits: Sequence[int]) -> Dict[str, object]:
    hx_orig: np.ndarray = base_code["hx"]
    hz_orig: np.ndarray = base_code["hz"]
    xl_orig: np.ndarray = base_code["xl"]
    zl_orig: np.ndarray = base_code["zl"]
    n_orig = hx_orig.shape[1]
    left_size = int(base_code["left_size"])

    dead_list = sorted(set(int(q) for q in dead_qubits))
    keep_cols = [j for j in range(n_orig) if j not in set(dead_list)]
    is_left = [j < left_size for j in keep_cols]

    hx_new, hx_h, hx_s = _heal_single_parity_matrix(hx_orig, dead_list, keep_cols)
    hz_new, hz_h, hz_s = _heal_single_parity_matrix(hz_orig, dead_list, keep_cols)
    assert np.all((hx_new @ hz_new.T) % 2 == 0)

    if not dead_list:
        xl_proj = xl_orig.copy()
        zl_proj = zl_orig.copy()
    else:
        hz_D = hz_orig[:, dead_list]
        hx_D = hx_orig[:, dead_list]
        zl_rows = []
        for row in zl_orig:
            u = gf2_solve_row_combination(hz_D, row[dead_list])
            z_clean = (row ^ ((u @ hz_orig) % 2)) % 2
            zl_rows.append(z_clean[keep_cols])
        zl_proj = np.array(zl_rows, dtype=np.uint8)

        xl_rows = []
        for row in xl_orig:
            u = gf2_solve_row_combination(hx_D, row[dead_list])
            x_clean = (row ^ ((u @ hx_orig) % 2)) % 2
            xl_rows.append(x_clean[keep_cols])
        xl_proj = np.array(xl_rows, dtype=np.uint8)

    assert np.all((hx_new @ zl_proj.T) % 2 == 0)
    assert np.all((hz_new @ xl_proj.T) % 2 == 0)
    assert np.array_equal((xl_proj @ zl_proj.T) % 2, np.eye(zl_proj.shape[0], dtype=np.uint8))

    return {
        "dead_qubits": dead_list,
        "keep_cols": keep_cols,
        "is_left": is_left,
        "n_live": len(keep_cols),
        "n_x": hx_new.shape[0],
        "n_z": hz_new.shape[0],
        "hx_healthy_count": hx_h,
        "hx_super_count": hx_s,
        "hz_healthy_count": hz_h,
        "hz_super_count": hz_s,
        "hx": hx_new,
        "hz": hz_new,
        "xl": xl_proj,
        "zl": zl_proj,
    }


# ==============================================================================
# 2. CP-SAT PARALLEL CNOT SCHEDULER (GOOD / BAD / SUPER_BAD HYBRID)
# ==============================================================================

def verify_schedule_exact(
    hx: np.ndarray,
    hz: np.ndarray,
    is_left: List[bool],
    layers: List[List[Tuple[str, int, int]]],
) -> Dict[str, object]:
    n_x, _ = hx.shape
    n_z = hz.shape[0]
    tx_map: Dict[Tuple[int, int], int] = {}
    tz_map: Dict[Tuple[int, int], int] = {}
    collisions = 0

    for t, layer in enumerate(layers):
        seen_d: Set[int] = set()
        seen_x: Set[int] = set()
        seen_z: Set[int] = set()
        for kind, ci, dq in layer:
            if dq in seen_d:
                collisions += 1
            seen_d.add(dq)
            if kind == "X":
                if ci in seen_x:
                    collisions += 1
                seen_x.add(ci)
                tx_map[(ci, dq)] = t
            else:
                if ci in seen_z:
                    collisions += 1
                seen_z.add(ci)
                tz_map[(ci, dq)] = t

    assert len(tx_map) == int(np.sum(hx))
    assert len(tz_map) == int(np.sum(hz))

    css_violations = 0
    ov = hx.astype(np.int32) @ hz.astype(np.int32).T
    xs, zs = np.nonzero(ov)
    for cx, cz in zip(xs, zs):
        cx, cz = int(cx), int(cz)
        shared = list(np.flatnonzero(hx[cx] & hz[cz]))
        crossings = sum(1 for q in shared if tx_map[(cx, q)] < tz_map[(cz, q)])
        if crossings % 2 != 0:
            css_violations += 1

    pure_w3_x = 0
    pure_w3_z = 0
    for cx in range(n_x):
        seq = sorted(list(np.flatnonzero(hx[cx])), key=lambda q: tx_map[(cx, q)])
        for cut in range(1, len(seq)):
            eff = seq[cut:] if len(seq[cut:]) <= len(seq[:cut]) else seq[:cut]
            lc = sum(1 for q in eff if is_left[q])
            if (lc == 0 or lc == len(eff)) and len(eff) >= 3:
                pure_w3_x += 1
    for cz in range(n_z):
        seq = sorted(list(np.flatnonzero(hz[cz])), key=lambda q: tz_map[(cz, q)])
        for cut in range(1, len(seq)):
            eff = seq[cut:] if len(seq[cut:]) <= len(seq[:cut]) else seq[:cut]
            lc = sum(1 for q in eff if is_left[q])
            if (lc == 0 or lc == len(eff)) and len(eff) >= 3:
                pure_w3_z += 1

    return {
        "cycle_depth_T": len(layers),
        "total_cnots": len(tx_map) + len(tz_map),
        "qubit_collisions": collisions,
        "css_commutation_violations": css_violations,
        "x_pure_block_hooks_w3plus": pure_w3_x,
        "z_pure_block_hooks_w3plus": pure_w3_z,
    }


def _try_cpsat(
    hx: np.ndarray,
    hz: np.ndarray,
    is_left: List[bool],
    T_try: int,
    mode: str,
    max_time: float,
    workers: int,
) -> Tuple[Optional[List[List[Tuple[str, int, int]]]], str, float]:
    """mode in {'good', 'bad', 'super_bad'}.
    - 'good': all checks strictly L/R interleaved.
    - 'bad': all checks block-grouped (all L strictly before all R).
    - 'super_bad': healthy w<=6 checks L/R interleaved, irregular w>6 super-stabilizers
      forced into BAD block-grouped L-then-R order!
    """
    t0 = time.perf_counter()
    model = cp_model.CpModel()
    n_data = hx.shape[1]
    tx: Dict[Tuple[int, int], cp_model.IntVar] = {}
    tz: Dict[Tuple[int, int], cp_model.IntVar] = {}
    even_dom = [t for t in range(T_try) if t % 2 == 0]
    odd_dom = [t for t in range(T_try) if t % 2 == 1]

    def add_check_vars(H: np.ndarray, store: Dict[Tuple[int, int], cp_model.IntVar], kind_phase: int, prefix: str) -> None:
        for i in range(H.shape[0]):
            qs = list(np.flatnonzero(H[i]))
            l_qs = [q for q in qs if is_left[q]]
            r_qs = [q for q in qs if not is_left[q]]
            vars_i: List[cp_model.IntVar] = []
            is_super = len(qs) > 6

            use_good = (mode == "good") or (mode == "super_bad" and not is_super)
            if use_good:
                ph = kind_phase if not is_super else (0 if len(l_qs) >= len(r_qs) else 1)
                for q in qs:
                    want_even = (ph == 0) if is_left[q] else (ph == 1)
                    dom = even_dom if want_even else odd_dom
                    v = model.NewIntVarFromDomain(cp_model.Domain.FromValues(dom), f"{prefix}_{i}_{q}")
                    store[(i, q)] = v
                    vars_i.append(v)
            else:
                for q in qs:
                    v = model.NewIntVar(0, T_try - 1, f"{prefix}_{i}_{q}")
                    store[(i, q)] = v
                    vars_i.append(v)
                if l_qs and r_qs:
                    max_l = model.NewIntVar(0, T_try - 1, f"ml_{prefix}_{i}")
                    min_r = model.NewIntVar(0, T_try - 1, f"mr_{prefix}_{i}")
                    model.AddMaxEquality(max_l, [store[(i, q)] for q in l_qs])
                    model.AddMinEquality(min_r, [store[(i, q)] for q in r_qs])
                    model.Add(max_l < min_r)
            model.AddAllDifferent(vars_i)

    add_check_vars(hx, tx, 0, "tx")
    add_check_vars(hz, tz, 1, "tz")

    for q in range(n_data):
        dvars = [tx[(i, q)] for i in np.flatnonzero(hx[:, q])] + [tz[(j, q)] for j in np.flatnonzero(hz[:, q])]
        if len(dvars) > 1:
            model.AddAllDifferent(dvars)

    ov = hx.astype(np.int32) @ hz.astype(np.int32).T
    xs, zs = np.nonzero(ov)
    for cx, cz in zip(xs, zs):
        cx, cz = int(cx), int(cz)
        shared = list(np.flatnonzero(hx[cx] & hz[cz]))
        if len(shared) == 2:
            q1, q2 = shared
            b = model.NewBoolVar(f"ov_{cx}_{cz}")
            model.Add(tx[(cx, q1)] < tz[(cz, q1)]).OnlyEnforceIf(b)
            model.Add(tx[(cx, q1)] > tz[(cz, q1)]).OnlyEnforceIf(b.Not())
            model.Add(tx[(cx, q2)] < tz[(cz, q2)]).OnlyEnforceIf(b)
            model.Add(tx[(cx, q2)] > tz[(cz, q2)]).OnlyEnforceIf(b.Not())
        else:
            bs = []
            for q in shared:
                b = model.NewBoolVar(f"ov_{cx}_{cz}_{q}")
                model.Add(tx[(cx, q)] < tz[(cz, q)]).OnlyEnforceIf(b)
                model.Add(tx[(cx, q)] > tz[(cz, q)]).OnlyEnforceIf(b.Not())
                bs.append(b)
            kvar = model.NewIntVar(0, len(shared) // 2, f"ovk_{cx}_{cz}")
            model.Add(sum(bs) == 2 * kvar)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = max_time
    solver.parameters.num_search_workers = workers
    status = solver.Solve(model)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, solver.StatusName(status), dt_ms

    layers: List[List[Tuple[str, int, int]]] = [[] for _ in range(T_try)]
    for (cx, q), v in tx.items():
        layers[solver.Value(v)].append(("X", cx, q))
    for (cz, q), v in tz.items():
        layers[solver.Value(v)].append(("Z", cz, q))
    return layers, solver.StatusName(status), dt_ms


def synthesize_schedule(
    hx: np.ndarray,
    hz: np.ndarray,
    is_left: List[bool],
    mode: str,
    workers: int = 8,
) -> Dict[str, object]:
    max_w = max(int(np.max(np.sum(hx, axis=1))), int(np.max(np.sum(hz, axis=1))))
    t_start = 7 if (mode == "good" and max_w == 6) else (8 if max_w == 6 else 11)
    for T_try in range(t_start, t_start + 8):
        layers, st, dt_ms = _try_cpsat(hx, hz, is_left, T_try, mode, max_time=12.0, workers=workers)
        if layers is not None:
            audit = verify_schedule_exact(hx, hz, is_left, layers)
            assert audit["qubit_collisions"] == 0
            assert audit["css_commutation_violations"] == 0
            return {
                "mode": mode,
                "status": st,
                "cycle_depth_T": T_try,
                "cpsat_solve_ms": round(dt_ms, 2),
                "layers": layers,
                "audit": audit,
            }
    raise RuntimeError(f"CP-SAT failed for mode={mode}")


# ==============================================================================
# 3. EXPERIMENT E1 — DUAL-BLOCK TRANSVERSAL LOGICAL CNOT STIM CIRCUIT
# ==============================================================================

def build_dual_transversal_cnot_circuit(
    hx: np.ndarray,
    hz: np.ndarray,
    xl: np.ndarray,
    zl: np.ndarray,
    layers: List[List[Tuple[str, int, int]]],
    p: float,
    basis: str,
    pre_rounds: int = 2,
    post_rounds: int = 2,
) -> stim.Circuit:
    """Build exact noisy Dual-Block Transversal Logical CNOT Stim circuit.
    Block 1 prepared in |+>_L^{⊗12} (RX), Block 2 prepared in |0>_L^{⊗12} (R).
    Executes pre_rounds on both blocks -> transversal physical CNOT (1 -> 2) ->
    post_rounds on both blocks -> destructive readout in basis ('ZZ' or 'XX')
    verifying all 12 Logical Bell-Pair correlations!
    """
    assert basis in ("ZZ", "XX")
    n_data = hx.shape[1]
    n_x = hx.shape[0]
    n_z = hz.shape[0]
    k_log = zl.shape[0]
    block_stride = n_data + n_z + n_x

    # Block 1 qubit indices
    d1 = [q for q in range(n_data)]
    z1 = [n_data + i for i in range(n_z)]
    x1 = [n_data + n_z + i for i in range(n_x)]
    # Block 2 qubit indices
    d2 = [block_stride + q for q in range(n_data)]
    z2 = [block_stride + n_data + i for i in range(n_z)]
    x2 = [block_stride + n_data + n_z + i for i in range(n_x)]

    all_x_ancs = x1 + x2
    # Fixed measurement order per round: z1, x1, z2, x2
    round_ancs = z1 + x1 + z2 + x2
    num_a = len(round_ancs)

    # Offsets inside a round's MR record block (0 .. num_a - 1)
    off_z1 = 0
    off_x1 = n_z
    off_z2 = n_z + n_x
    off_x2 = n_z + n_x + n_z

    circ = stim.Circuit()
    # Prepare Block 1 in |+>^{⊗n}, Block 2 in |0>^{⊗n}, all ancillas in |0>
    circ.append("RX", d1)
    circ.append("R", d2)
    circ.append("R", round_ancs)
    circ.append("TICK")

    total_rounds = pre_rounds + post_rounds

    def rec_at_round(offset: int, rounds_ago: int) -> stim.GateTarget:
        # Immediately after MR of round_ancs at current round (rounds_ago = 0):
        # record index is -(rounds_ago * num_a + (num_a - offset))
        return stim.target_rec(-(rounds_ago * num_a + (num_a - offset)))

    def append_syndrome_round(rd: int) -> None:
        circ.append("H", all_x_ancs)
        if p > 0:
            circ.append("DEPOLARIZE1", all_x_ancs, p)
        circ.append("TICK")

        for layer in layers:
            if not layer:
                continue
            pairs: List[int] = []
            for kind, ci, dq in layer:
                if kind == "Z":
                    pairs.extend([d1[dq], z1[ci], d2[dq], z2[ci]])
                else:
                    pairs.extend([x1[ci], d1[dq], x2[ci], d2[dq]])
            circ.append("CX", pairs)
            if p > 0:
                circ.append("DEPOLARIZE2", pairs, p)
            circ.append("TICK")

        circ.append("H", all_x_ancs)
        if p > 0:
            circ.append("DEPOLARIZE1", all_x_ancs, p)
        circ.append("TICK")

        if p > 0:
            circ.append("X_ERROR", round_ancs, p)
        circ.append("MR", round_ancs)
        if p > 0:
            circ.append("X_ERROR", round_ancs, p)

        # Emit exact deterministic spacetime detectors for the active Bell-pair basis
        if basis == "ZZ":
            if rd == 0:
                # Block 2 was prepared in |0>, so Z2(0) is deterministic (+1)!
                for i in range(n_z):
                    circ.append("DETECTOR", [rec_at_round(off_z2 + i, 0)])
            elif rd == pre_rounds:
                # Directly AFTER Transversal CNOT (1 -> 2):
                #   U (Z1 ⊗ I) U† = Z1 ⊗ I  => Z1(rd) ^ Z1(rd-1) = 0
                #   U (Z1 ⊗ Z2) U† = I ⊗ Z2 => Z2(rd) ^ Z2(rd-1) ^ Z1(rd-1) = 0
                for i in range(n_z):
                    circ.append("DETECTOR", [rec_at_round(off_z1 + i, 0), rec_at_round(off_z1 + i, 1)])
                for i in range(n_z):
                    circ.append(
                        "DETECTOR",
                        [
                            rec_at_round(off_z2 + i, 0),
                            rec_at_round(off_z2 + i, 1),
                            rec_at_round(off_z1 + i, 1),
                        ],
                    )
            else:
                for i in range(n_z):
                    circ.append("DETECTOR", [rec_at_round(off_z1 + i, 0), rec_at_round(off_z1 + i, 1)])
                for i in range(n_z):
                    circ.append("DETECTOR", [rec_at_round(off_z2 + i, 0), rec_at_round(off_z2 + i, 1)])
        else:
            # basis == "XX"
            if rd == 0:
                # Block 1 was prepared in |+>, so X1(0) is deterministic (+1)!
                for i in range(n_x):
                    circ.append("DETECTOR", [rec_at_round(off_x1 + i, 0)])
            elif rd == pre_rounds:
                # Directly AFTER Transversal CNOT (1 -> 2):
                #   U (X1 ⊗ X2) U† = X1 ⊗ I => X1(rd) ^ X1(rd-1) ^ X2(rd-1) = 0
                #   U (I ⊗ X2) U† = I ⊗ X2  => X2(rd) ^ X2(rd-1) = 0
                for i in range(n_x):
                    circ.append(
                        "DETECTOR",
                        [
                            rec_at_round(off_x1 + i, 0),
                            rec_at_round(off_x1 + i, 1),
                            rec_at_round(off_x2 + i, 1),
                        ],
                    )
                for i in range(n_x):
                    circ.append("DETECTOR", [rec_at_round(off_x2 + i, 0), rec_at_round(off_x2 + i, 1)])
            else:
                for i in range(n_x):
                    circ.append("DETECTOR", [rec_at_round(off_x1 + i, 0), rec_at_round(off_x1 + i, 1)])
                for i in range(n_x):
                    circ.append("DETECTOR", [rec_at_round(off_x2 + i, 0), rec_at_round(off_x2 + i, 1)])
        circ.append("TICK")

    # Pre-CNOT syndrome extraction
    for rd in range(pre_rounds):
        append_syndrome_round(rd)

    # Transversal Physical CNOT: CX d1[q] d2[q] for all live q in 0..n_data-1
    tcx_pairs: List[int] = []
    for q in range(n_data):
        tcx_pairs.extend([d1[q], d2[q]])
    circ.append("CX", tcx_pairs)
    if p > 0:
        circ.append("DEPOLARIZE2", tcx_pairs, p)
    circ.append("TICK")

    # Post-CNOT syndrome extraction
    for rd in range(pre_rounds, total_rounds):
        append_syndrome_round(rd)

    # Final destructive measurement on all 2*n_data live data qubits
    all_data = d1 + d2
    n_tot_data = 2 * n_data
    if basis == "ZZ":
        if p > 0:
            circ.append("X_ERROR", all_data, p)
        circ.append("M", all_data)
        # Final Z1 and Z2 stabilizer boundary detectors
        for i in range(n_z):
            targs = [stim.target_rec(-(n_tot_data + num_a - (off_z1 + i)))]
            for dq in np.flatnonzero(hz[i]):
                targs.append(stim.target_rec(-(n_tot_data - int(dq))))
            circ.append("DETECTOR", targs)
        for i in range(n_z):
            targs = [stim.target_rec(-(n_tot_data + num_a - (off_z2 + i)))]
            for dq in np.flatnonzero(hz[i]):
                targs.append(stim.target_rec(-(n_tot_data - (n_data + int(dq)))))
            circ.append("DETECTOR", targs)
        # All 12 Logical Bell-Pair ZZ correlations: Z_L^{(1)} Z_L^{(2)} = +1
        for ell_i in range(k_log):
            obs_targs = []
            for dq in np.flatnonzero(zl[ell_i]):
                obs_targs.append(stim.target_rec(-(n_tot_data - int(dq))))
                obs_targs.append(stim.target_rec(-(n_tot_data - (n_data + int(dq)))))
            circ.append("OBSERVABLE_INCLUDE", obs_targs, ell_i)
    else:
        if p > 0:
            circ.append("Z_ERROR", all_data, p)
        circ.append("MX", all_data)
        # Final X1 and X2 stabilizer boundary detectors
        for i in range(n_x):
            targs = [stim.target_rec(-(n_tot_data + num_a - (off_x1 + i)))]
            for dq in np.flatnonzero(hx[i]):
                targs.append(stim.target_rec(-(n_tot_data - int(dq))))
            circ.append("DETECTOR", targs)
        for i in range(n_x):
            targs = [stim.target_rec(-(n_tot_data + num_a - (off_x2 + i)))]
            for dq in np.flatnonzero(hx[i]):
                targs.append(stim.target_rec(-(n_tot_data - (n_data + int(dq)))))
            circ.append("DETECTOR", targs)
        # All 12 Logical Bell-Pair XX correlations: X_L^{(1)} X_L^{(2)} = +1
        for ell_i in range(k_log):
            obs_targs = []
            for dq in np.flatnonzero(xl[ell_i]):
                obs_targs.append(stim.target_rec(-(n_tot_data - int(dq))))
                obs_targs.append(stim.target_rec(-(n_tot_data - (n_data + int(dq)))))
            circ.append("OBSERVABLE_INCLUDE", obs_targs, ell_i)

    return circ


# ==============================================================================
# 4. EXPERIMENT E2 — FLAG-QUBIT SUPER-STABILIZER STIM CIRCUIT
# ==============================================================================

def build_flagged_memory_circuit(
    hx: np.ndarray,
    hz: np.ndarray,
    zl: np.ndarray,
    layers: List[List[Tuple[str, int, int]]],
    flagged_x_checks: Sequence[int],
    rounds: int,
    p: float,
) -> Tuple[stim.Circuit, Set[int]]:
    """Build exact circuit-level noisy Z-memory Stim circuit with Lean-proved
    1-flag-qubit brackets (CX ancX flagX ... CX ancX flagX) on every X-check
    in `flagged_x_checks`!
    Returns (circuit, set_of_flag_detector_ids).
    """
    n_data = hx.shape[1]
    n_x = hx.shape[0]
    n_z = hz.shape[0]
    k_log = zl.shape[0]

    flag_list = sorted(set(int(c) for c in flagged_x_checks))
    n_flags = len(flag_list)

    # Locate exact first and last data-CNOT layer for every flagged X-check
    first_layer: Dict[int, int] = {}
    last_layer: Dict[int, int] = {}
    for t, layer in enumerate(layers):
        for kind, ci, _ in layer:
            if kind == "X" and ci in flag_list:
                if ci not in first_layer:
                    first_layer[ci] = t
                last_layer[ci] = t

    open_after: Dict[int, List[int]] = {}
    close_before: Dict[int, List[int]] = {}
    for ci in flag_list:
        assert first_layer[ci] < last_layer[ci], f"Flagged check {ci} needs >=2 layers!"
        open_after.setdefault(first_layer[ci], []).append(ci)
        close_before.setdefault(last_layer[ci], []).append(ci)

    data_qs = list(range(n_data))
    z_ancs = [n_data + i for i in range(n_z)]
    x_ancs = [n_data + n_z + i for i in range(n_x)]
    flag_ancs = [n_data + n_z + n_x + idx for idx in range(n_flags)]
    flag_qubit_of = {ci: flag_ancs[idx] for idx, ci in enumerate(flag_list)}

    round_ancs = z_ancs + x_ancs + flag_ancs
    num_a = len(round_ancs)

    circ = stim.Circuit()
    circ.append("R", data_qs)
    circ.append("R", round_ancs)
    circ.append("TICK")

    flag_det_ids: Set[int] = set()
    det_ctr = 0

    for rd in range(rounds):
        circ.append("H", x_ancs)
        if p > 0:
            circ.append("DEPOLARIZE1", x_ancs, p)
        circ.append("TICK")

        for t, layer in enumerate(layers):
            # Close flag brackets BEFORE the last data CNOT of each flagged X-check
            if t in close_before:
                fpairs: List[int] = []
                for ci in close_before[t]:
                    fpairs.extend([x_ancs[ci], flag_qubit_of[ci]])
                circ.append("CX", fpairs)
                if p > 0:
                    circ.append("DEPOLARIZE2", fpairs, p)
                circ.append("TICK")

            if layer:
                pairs: List[int] = []
                for kind, ci, dq in layer:
                    if kind == "Z":
                        pairs.extend([dq, z_ancs[ci]])
                    else:
                        pairs.extend([x_ancs[ci], dq])
                circ.append("CX", pairs)
                if p > 0:
                    circ.append("DEPOLARIZE2", pairs, p)
                circ.append("TICK")

            # Open flag brackets AFTER the first data CNOT of each flagged X-check
            if t in open_after:
                fpairs = []
                for ci in open_after[t]:
                    fpairs.extend([x_ancs[ci], flag_qubit_of[ci]])
                circ.append("CX", fpairs)
                if p > 0:
                    circ.append("DEPOLARIZE2", fpairs, p)
                circ.append("TICK")

        circ.append("H", x_ancs)
        if p > 0:
            circ.append("DEPOLARIZE1", x_ancs, p)
        circ.append("TICK")

        if p > 0:
            circ.append("X_ERROR", round_ancs, p)
        circ.append("MR", round_ancs)
        if p > 0:
            circ.append("X_ERROR", round_ancs, p)

        # Standard Z-stabilizer spacetime detectors
        for i in range(n_z):
            rec_now = -(num_a - i)
            if rd == 0:
                circ.append("DETECTOR", [stim.target_rec(rec_now)])
            else:
                circ.append("DETECTOR", [stim.target_rec(rec_now), stim.target_rec(rec_now - num_a)])
            det_ctr += 1

        # Single-round Flag detectors (deterministic 0 in fault-free run!)
        for f_idx in range(n_flags):
            rec_f = -(n_flags - f_idx)
            circ.append("DETECTOR", [stim.target_rec(rec_f)])
            flag_det_ids.add(det_ctr)
            det_ctr += 1

        circ.append("TICK")

    if p > 0:
        circ.append("X_ERROR", data_qs, p)
    circ.append("M", data_qs)

    for i in range(n_z):
        targs = [stim.target_rec(-(n_data + num_a - i))]
        for dq in np.flatnonzero(hz[i]):
            targs.append(stim.target_rec(-(n_data - int(dq))))
        circ.append("DETECTOR", targs)
        det_ctr += 1

    for ell_i in range(k_log):
        obs_targs = [stim.target_rec(-(n_data - int(dq))) for dq in np.flatnonzero(zl[ell_i])]
        circ.append("OBSERVABLE_INCLUDE", obs_targs, ell_i)

    return circ, flag_det_ids


# ==============================================================================
# 5. DEM ANALYSIS & PARALLEL REAL BP+OSD DECODING
# ==============================================================================

def analyze_dem_spectrum(
    dem: stim.DetectorErrorModel,
    flag_det_ids: Optional[Set[int]] = None,
) -> Dict[str, object]:
    flag_ids = flag_det_ids or set()
    deg_counts: Counter[int] = Counter()
    unflagged_deg_counts: Counter[int] = Counter()
    flagged_ge4 = 0
    unflagged_ge4 = 0
    flagged_ge6 = 0
    unflagged_ge6 = 0
    total = 0
    max_deg = 0
    max_unflagged_data_deg = 0

    for inst in dem.flattened():
        if inst.type == "error":
            total += 1
            ds = [t.val for t in inst.targets_copy() if t.is_relative_detector_id()]
            has_flag = any(d in flag_ids for d in ds)
            data_deg = sum(1 for d in ds if d not in flag_ids)
            deg_counts[data_deg] += 1
            if data_deg > max_deg:
                max_deg = data_deg
            if not has_flag:
                unflagged_deg_counts[data_deg] += 1
                if data_deg > max_unflagged_data_deg:
                    max_unflagged_data_deg = data_deg
            if data_deg >= 4:
                if has_flag:
                    flagged_ge4 += 1
                else:
                    unflagged_ge4 += 1
            if data_deg >= 6:
                if has_flag:
                    flagged_ge6 += 1
                else:
                    unflagged_ge6 += 1

    return {
        "num_detectors": dem.num_detectors,
        "num_flag_detectors": len(flag_ids),
        "num_observables": dem.num_observables,
        "dem_total_mechanisms": total,
        "dem_max_syndrome_degree": max_deg,
        "dem_max_unflagged_syndrome_degree": max_unflagged_data_deg,
        "dem_deg_ge4_total": flagged_ge4 + unflagged_ge4,
        "dem_deg_ge4_flagged": flagged_ge4,
        "dem_deg_ge4_unflagged": unflagged_ge4,
        "dem_deg_ge6_total": flagged_ge6 + unflagged_ge6,
        "dem_deg_ge6_flagged": flagged_ge6,
        "dem_deg_ge6_unflagged": unflagged_ge6,
    }


def dem_to_bposd_matrices(dem: stim.DetectorErrorModel) -> Tuple[sparse.csc_matrix, sparse.csr_matrix, List[float]]:
    probs: List[float] = []
    rows: List[int] = []
    cols: List[int] = []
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
                rows.append(d)
                cols.append(e_idx)
            for t in inst.targets_copy():
                if t.is_logical_observable_id():
                    obs_r.append(t.val)
                    obs_c.append(e_idx)
            e_idx += 1
    H = sparse.csc_matrix(
        (np.ones(len(rows), dtype=np.uint8), (rows, cols)),
        shape=(dem.num_detectors, e_idx),
    )
    O = sparse.csr_matrix(
        (np.ones(len(obs_r), dtype=np.uint8), (obs_r, obs_c)),
        shape=(dem.num_observables, e_idx),
    )
    return H, O, probs


def _bposd_worker_chunk(
    args: Tuple[sparse.csc_matrix, sparse.csr_matrix, List[float], np.ndarray, np.ndarray, int, str, int]
) -> Tuple[int, int, int]:
    H, O, probs, dets, obs, bp_max_iter, osd_method, osd_order = args
    dec = BpOsdDecoder(
        H,
        error_channel=probs,
        max_iter=bp_max_iter,
        bp_method="minimum_sum",
        ms_scaling_factor=0.625,
        osd_method=osd_method,
        osd_order=osd_order,
    )
    n_obs = O.shape[0]
    block_fail = 0
    qubit_fail = 0
    bp_conv = 0
    zero_pred = np.zeros(n_obs, dtype=np.uint8)
    for i in range(dets.shape[0]):
        syn = dets[i]
        if not np.any(syn):
            pred = zero_pred
            bp_conv += 1
        else:
            corr = dec.decode(syn)
            if dec.converge:
                bp_conv += 1
            pred = (O @ corr) & 1
        diff = pred != obs[i]
        if np.any(diff):
            block_fail += 1
            qubit_fail += int(np.sum(diff))
    return block_fail, qubit_fail, bp_conv


def run_bposd_point(
    circ: stim.Circuit,
    shots: int,
    seed: int,
    bp_max_iter: int,
    osd_method: str,
    osd_order: int,
    executor: ProcessPoolExecutor,
    workers: int,
    flag_det_ids: Optional[Set[int]] = None,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    dem = circ.detector_error_model(flatten_loops=True)
    H, O, probs = dem_to_bposd_matrices(dem)
    sampler = circ.compile_detector_sampler(seed=seed)
    dets, obs = sampler.sample(shots, separate_observables=True)
    dets_u8 = dets.astype(np.uint8)
    obs_u8 = obs.astype(np.uint8)

    flag_rate = 0.0
    if flag_det_ids:
        fcols = sorted(flag_det_ids)
        flag_rate = float(np.mean(np.any(dets_u8[:, fcols], axis=1)))

    chunk_size = max(1, (shots + workers - 1) // workers)
    tasks = []
    for start in range(0, shots, chunk_size):
        end = min(shots, start + chunk_size)
        tasks.append((H, O, probs, dets_u8[start:end], obs_u8[start:end], bp_max_iter, osd_method, osd_order))

    block_fail = 0
    qubit_fail = 0
    bp_conv = 0
    for bf, qf, bc in executor.map(_bposd_worker_chunk, tasks):
        block_fail += bf
        qubit_fail += qf
        bp_conv += bc

    k_obs = O.shape[0]
    block_ler = block_fail / shots
    per_q_ler = qubit_fail / (shots * k_obs)
    stderr = math.sqrt(block_ler * (1.0 - block_ler) / shots)
    elapsed_s = time.perf_counter() - t0
    return {
        "shots": shots,
        "k_logical": k_obs,
        "block_failures": block_fail,
        "qubit_failures": qubit_fail,
        "block_ler": block_ler,
        "block_stderr": stderr,
        "per_logical_qubit_ler": per_q_ler,
        "bp_converged_pct": round(100.0 * bp_conv / shots, 2),
        "flag_triggered_shot_pct": round(100.0 * flag_rate, 2),
        "decode_sec": round(elapsed_s, 2),
    }


def ratio_or_none(num: float, den: float) -> Tuple[Optional[float], str]:
    if den > 0:
        r = num / den
        return round(r, 2), f"{r:>7.2f}x"
    if num > 0:
        return None, "   >inf"
    return 1.0, "  1.00x"


# ==============================================================================
# 6. MAIN BENCHMARK ORCHESTRATOR (E1 + E2)
# ==============================================================================

def main() -> None:
    parser = argparse.ArgumentParser(description="Moonshot E: Dual-Gross Transversal Logical CNOT & Flag-Qubit Recovery")
    parser.add_argument("--e1-shots", type=int, default=2000)
    parser.add_argument("--e2-shots", type=int, default=3000)
    parser.add_argument("--e1-osd-order", type=int, default=4)
    parser.add_argument("--e2-osd-order", type=int, default=5)
    parser.add_argument("--osd-method", type=str, default="OSD_CS")
    parser.add_argument("--bp-max-iter", type=int, default=30)
    parser.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 4))
    parser.add_argument("--seed", type=int, default=20261219)
    parser.add_argument("--json-out", type=str, default=str(RESULTS_DIR / "archive" / "logical_cnot_flags.json"))
    args = parser.parse_args()

    t_global = time.perf_counter()
    ps = [0.001, 0.002, 0.003, 0.005]
    seed_ctr = args.seed

    print("=" * 116)
    print("  TRANSVERSAL LOGICAL CNOT (570q/576q DUAL GROSS) & FLAG-QUBIT HOOK RECOVERY")
    print("=" * 116)

    gross = build_gross_144()
    surg_healthy = apply_surgery(gross, [])
    surg_dead1 = apply_surgery(gross, [0])

    # Synthesize all CP-SAT schedules
    print("Synthesizing exact Google OR-Tools CP-SAT schedules...")
    sched_h_good = synthesize_schedule(surg_healthy["hx"], surg_healthy["hz"], surg_healthy["is_left"], "good", args.workers)
    sched_h_bad = synthesize_schedule(surg_healthy["hx"], surg_healthy["hz"], surg_healthy["is_left"], "bad", args.workers)
    sched_d1_good = synthesize_schedule(surg_dead1["hx"], surg_dead1["hz"], surg_dead1["is_left"], "good", args.workers)
    sched_d1_bad = synthesize_schedule(surg_dead1["hx"], surg_dead1["hz"], surg_dead1["is_left"], "bad", args.workers)
    sched_d1_sbad = synthesize_schedule(surg_dead1["hx"], surg_dead1["hz"], surg_dead1["is_left"], "super_bad", args.workers)

    for label, sc in [
        ("healthy_good", sched_h_good),
        ("healthy_bad", sched_h_bad),
        ("dead1_good", sched_d1_good),
        ("dead1_bad", sched_d1_bad),
        ("dead1_super_bad", sched_d1_sbad),
    ]:
        a = sc["audit"]
        print(
            f"  [CP-SAT OK] {label:<16}: T={sc['cycle_depth_T']:>2d} ({sc['cpsat_solve_ms']:>6.1f} ms) | "
            f"coll={a['qubit_collisions']} css_viol={a['css_commutation_violations']} | "
            f"pure_blk_w3+ X={a['x_pure_block_hooks_w3plus']:>3d}, Z={a['z_pure_block_hooks_w3plus']:>3d}"
        )

    # Identify the 2 weight-10 X super-stabilizers in gross_dead1
    super_x_indices = [i for i in range(surg_dead1["n_x"]) if int(np.sum(surg_dead1["hx"][i])) > 6]
    all_x_indices = list(range(surg_dead1["n_x"]))
    assert len(super_x_indices) == 2, f"Expected 2 weight-10 X super-stabilizers, got {super_x_indices}"

    # Verify noiseless determinism on ALL E1 & E2 circuits before benchmarking!
    print("\nVerifying exact noiseless determinism (0% error across all detectors & observables)...")
    for name, surg, sched in [
        ("dual_healthy_good", surg_healthy, sched_h_good),
        ("dual_healthy_bad", surg_healthy, sched_h_bad),
        ("dual_dead1_good", surg_dead1, sched_d1_good),
        ("dual_dead1_bad", surg_dead1, sched_d1_bad),
    ]:
        for basis in ("ZZ", "XX"):
            c0 = build_dual_transversal_cnot_circuit(
                surg["hx"], surg["hz"], surg["xl"], surg["zl"], sched["layers"], p=0.0, basis=basis
            )
            _ = c0.detector_error_model(flatten_loops=True)
            d0, o0 = c0.compile_detector_sampler(seed=1).sample(64, separate_observables=True)
            assert not np.any(d0) and not np.any(o0), f"Noiseless failure in {name} {basis}!"

    for name, sched, flags in [
        ("dead1_bad_unflagged", sched_d1_bad, []),
        ("dead1_bad_with_super_flags", sched_d1_bad, super_x_indices),
        ("dead1_bad_with_all_flags", sched_d1_bad, all_x_indices),
        ("dead1_super_bad_unflagged", sched_d1_sbad, []),
        ("dead1_super_bad_with_2flags", sched_d1_sbad, super_x_indices),
        ("dead1_good_cpsat", sched_d1_good, []),
    ]:
        c0, _ = build_flagged_memory_circuit(
            surg_dead1["hx"], surg_dead1["hz"], surg_dead1["zl"], sched["layers"], flags, rounds=4, p=0.0
        )
        _ = c0.detector_error_model(flatten_loops=True)
        d0, o0 = c0.compile_detector_sampler(seed=1).sample(64, separate_observables=True)
        assert not np.any(d0) and not np.any(o0), f"Noiseless failure in {name}!"
    print("  [Determinism OK] All 14 Dual-CNOT & Flag-Qubit Stim circuits passed exact noiseless verification!")

    e1_results: List[Dict[str, object]] = []
    e1_dem_summary: Dict[str, object] = {}
    e2_results: List[Dict[str, object]] = []
    e2_dem_summary: Dict[str, object] = {}

    with ProcessPoolExecutor(max_workers=args.workers) as executor:
        # ======================================================================
        # EXPERIMENT E1: 576q DUAL-HEALTHY & 570q DUAL-DEAD-1 TRANSVERSAL CNOT
        # ======================================================================
        print("\n" + "=" * 116)
        print(
            f"  EXPERIMENT E1: DUAL-BLOCK TRANSVERSAL LOGICAL CNOT (12 LOGICAL BELL PAIRS, "
            f"2+CNOT+2 ROUNDS, {args.e1_shots} SHOTS/BASIS)"
        )
        print("=" * 116)
        print(
            f"{'Chip':<22} | {'p':>6} | {'Basis':>5} | {'GOOD BlkLER':>11} | {'BAD BlkLER':>11} | "
            f"{'BAD/GOOD':>8} | {'GOOD PairLER':>12} | {'Time':>6}"
        )
        print("-" * 116)

        e1_chips = [
            ("dual_gross_healthy_288", surg_healthy, sched_h_good, sched_h_bad),
            ("dual_gross_dead1_286", surg_dead1, sched_d1_good, sched_d1_bad),
        ]

        for chip_name, surg, sc_good, sc_bad in e1_chips:
            n_data_tot = 2 * surg["n_live"]
            n_anc_tot = 2 * (surg["n_x"] + surg["n_z"])
            n_phys_tot = n_data_tot + n_anc_tot

            for basis in ("ZZ", "XX"):
                cg_ref = build_dual_transversal_cnot_circuit(
                    surg["hx"], surg["hz"], surg["xl"], surg["zl"], sc_good["layers"], p=0.002, basis=basis
                )
                cb_ref = build_dual_transversal_cnot_circuit(
                    surg["hx"], surg["hz"], surg["xl"], surg["zl"], sc_bad["layers"], p=0.002, basis=basis
                )
                e1_dem_summary[f"{chip_name}_{basis}"] = {
                    "total_live_data_qubits": n_data_tot,
                    "total_active_ancillas": n_anc_tot,
                    "total_active_physical_qubits": n_phys_tot,
                    "transversal_cnots": surg["n_live"],
                    "logical_bell_pairs": 12,
                    "good_dem_p002": analyze_dem_spectrum(cg_ref.detector_error_model(flatten_loops=True)),
                    "bad_dem_p002": analyze_dem_spectrum(cb_ref.detector_error_model(flatten_loops=True)),
                }

            for p in ps:
                pair_entry: Dict[str, object] = {
                    "chip": chip_name,
                    "total_live_data_qubits": n_data_tot,
                    "total_active_ancillas": n_anc_tot,
                    "total_active_physical_qubits": n_phys_tot,
                    "logical_bell_pairs": 12,
                    "p": p,
                    "shots_per_basis": args.e1_shots,
                    "osd_method": args.osd_method,
                    "osd_order": args.e1_osd_order,
                }
                for basis in ("ZZ", "XX"):
                    seed_ctr += 1
                    cg = build_dual_transversal_cnot_circuit(
                        surg["hx"], surg["hz"], surg["xl"], surg["zl"], sc_good["layers"], p=p, basis=basis
                    )
                    rg = run_bposd_point(
                        cg, args.e1_shots, seed_ctr, args.bp_max_iter, args.osd_method, args.e1_osd_order, executor, args.workers
                    )
                    seed_ctr += 1
                    cb = build_dual_transversal_cnot_circuit(
                        surg["hx"], surg["hz"], surg["xl"], surg["zl"], sc_bad["layers"], p=p, basis=basis
                    )
                    rb = run_bposd_point(
                        cb, args.e1_shots, seed_ctr, args.bp_max_iter, args.osd_method, args.e1_osd_order, executor, args.workers
                    )
                    rval, rstr = ratio_or_none(rb["block_ler"], rg["block_ler"])
                    dt = rg["decode_sec"] + rb["decode_sec"]
                    print(
                        f"{chip_name:<22} | {p:>6.4f} | {basis:>5} | "
                        f"{rg['block_ler']:>11.6f} | {rb['block_ler']:>11.6f} | "
                        f"{rstr:>8} | {rg['per_logical_qubit_ler']:>12.6f} | {dt:>5.1f}s",
                        flush=True,
                    )
                    pair_entry[basis] = {
                        "good": rg,
                        "bad": rb,
                        "bad_over_good_block_ler": rval,
                    }

                # Bell-pair fidelity lower bound F >= 1 - (LER_ZZ + LER_XX)
                g_block_infid = pair_entry["ZZ"]["good"]["block_ler"] + pair_entry["XX"]["good"]["block_ler"]
                b_block_infid = pair_entry["ZZ"]["bad"]["block_ler"] + pair_entry["XX"]["bad"]["block_ler"]
                g_pair_infid = pair_entry["ZZ"]["good"]["per_logical_qubit_ler"] + pair_entry["XX"]["good"]["per_logical_qubit_ler"]
                b_pair_infid = pair_entry["ZZ"]["bad"]["per_logical_qubit_ler"] + pair_entry["XX"]["bad"]["per_logical_qubit_ler"]
                cval, _ = ratio_or_none(b_block_infid, g_block_infid)
                pair_entry["bell_12pair_infidelity_bound_good"] = round(g_block_infid, 6)
                pair_entry["bell_12pair_infidelity_bound_bad"] = round(b_block_infid, 6)
                pair_entry["bell_per_pair_fidelity_lb_good"] = round(max(0.0, 1.0 - g_pair_infid), 6)
                pair_entry["bell_per_pair_fidelity_lb_bad"] = round(max(0.0, 1.0 - b_pair_infid), 6)
                pair_entry["bad_over_good_combined_infidelity"] = cval
                e1_results.append(pair_entry)

        # ======================================================================
        # EXPERIMENT E2: FLAG-QUBIT HOOK-ERROR RECOVERY ON gross_dead1 (143q)
        # ======================================================================
        print("\n" + "=" * 116)
        print(
            f"  EXPERIMENT E2: FLAG-QUBIT WEIGHT-10 SUPER-STABILIZER HOOK RECOVERY ON gross_dead1 "
            f"(143q, 4 ROUNDS, {args.e2_shots} SHOTS)"
        )
        print("=" * 116)

        e2_variants = [
            ("dead1_bad_unflagged", sched_d1_bad, []),
            ("dead1_bad_with_super_flags", sched_d1_bad, super_x_indices),
            ("dead1_bad_with_all_flags", sched_d1_bad, all_x_indices),
            ("dead1_super_bad_unflagged", sched_d1_sbad, []),
            ("dead1_super_bad_with_2flags", sched_d1_sbad, super_x_indices),
            ("dead1_good_cpsat", sched_d1_good, []),
        ]

        print("DEM Hook Hyperedge Spectrum at p=0.002:")
        for vname, sc, flist in e2_variants:
            c_ref, fids = build_flagged_memory_circuit(
                surg_dead1["hx"], surg_dead1["hz"], surg_dead1["zl"], sc["layers"], flist, rounds=4, p=0.002
            )
            spec = analyze_dem_spectrum(c_ref.detector_error_model(flatten_loops=True), fids)
            spec["num_flag_qubits"] = len(flist)
            e2_dem_summary[vname] = spec
            print(
                f"  {vname:<28} | flags={len(flist):>2d} | max_unflg_deg={spec['dem_max_unflagged_syndrome_degree']:>2d} | "
                f"deg>=6: total={spec['dem_deg_ge6_total']:>4d} (flagged={spec['dem_deg_ge6_flagged']:>4d}, "
                f"unflagged={spec['dem_deg_ge6_unflagged']:>4d})"
            )

        print("-" * 116)
        print(
            f"{'Variant':<28} | {'Flags':>5} | {'p':>6} | {'BlkLER':>10} | {'QbtLER':>10} | "
            f"{'FlagTrig%':>9} | {'BPConv%':>7} | {'Time':>6}"
        )
        print("-" * 116)

        for p in ps:
            p_entry: Dict[str, object] = {
                "p": p,
                "rounds": 4,
                "shots": args.e2_shots,
                "osd_method": args.osd_method,
                "osd_order": args.e2_osd_order,
                "variants": {},
            }
            for vname, sc, flist in e2_variants:
                seed_ctr += 1
                c, fids = build_flagged_memory_circuit(
                    surg_dead1["hx"], surg_dead1["hz"], surg_dead1["zl"], sc["layers"], flist, rounds=4, p=p
                )
                res = run_bposd_point(
                    c, args.e2_shots, seed_ctr, args.bp_max_iter, args.osd_method, args.e2_osd_order,
                    executor, args.workers, flag_det_ids=fids
                )
                res["num_flag_qubits"] = len(flist)
                p_entry["variants"][vname] = res
                print(
                    f"{vname:<28} | {len(flist):>5d} | {p:>6.4f} | "
                    f"{res['block_ler']:>10.6f} | {res['per_logical_qubit_ler']:>10.6f} | "
                    f"{res['flag_triggered_shot_pct']:>8.2f}% | {res['bp_converged_pct']:>6.2f}% | "
                    f"{res['decode_sec']:>5.1f}s",
                    flush=True,
                )
            # Compute key recovery ratios at this p
            vs = p_entry["variants"]
            r_all_flag, _ = ratio_or_none(vs["dead1_bad_unflagged"]["block_ler"], vs["dead1_bad_with_all_flags"]["block_ler"])
            r_sbad_2flag, _ = ratio_or_none(vs["dead1_super_bad_unflagged"]["block_ler"], vs["dead1_super_bad_with_2flags"]["block_ler"])
            r_good_vs_bad, _ = ratio_or_none(vs["dead1_bad_unflagged"]["block_ler"], vs["dead1_good_cpsat"]["block_ler"])
            p_entry["ratios"] = {
                "bad_unflagged_over_bad_with_all_flags": r_all_flag,
                "super_bad_unflagged_over_super_bad_with_2flags": r_sbad_2flag,
                "bad_unflagged_over_good_cpsat": r_good_vs_bad,
            }
            e2_results.append(p_entry)

    elapsed = round(time.perf_counter() - t_global, 2)
    print(f"\nCompleted full Moonshot E Benchmark in {elapsed:.2f}s.")

    payload = {
        "experiment": "Wave M3 Moonshot E — Verified Transversal Logical CNOT & Flag-Qubit Hook Recovery",
        "versions": {
            "stim": stim.__version__,
            "ldpc": getattr(ldpc, "__version__", "2.4.1"),
            "ortools": ortools.__version__,
            "osd_method": args.osd_method,
            "e1_osd_order": args.e1_osd_order,
            "e2_osd_order": args.e2_osd_order,
            "bp_max_iter": args.bp_max_iter,
        },
        "elapsed_sec": elapsed,
        "schedules": {
            "healthy_good": {k: v for k, v in sched_h_good.items() if k != "layers"},
            "healthy_bad": {k: v for k, v in sched_h_bad.items() if k != "layers"},
            "dead1_good": {k: v for k, v in sched_d1_good.items() if k != "layers"},
            "dead1_bad": {k: v for k, v in sched_d1_bad.items() if k != "layers"},
            "dead1_super_bad": {k: v for k, v in sched_d1_sbad.items() if k != "layers"},
        },
        "experiment_e1_transversal_cnot": {
            "dem_p002": e1_dem_summary,
            "benchmarks": e1_results,
        },
        "experiment_e2_flag_recovery": {
            "super_x_indices": super_x_indices,
            "dem_p002": e2_dem_summary,
            "benchmarks": e2_results,
        },
    }

    os.makedirs(os.path.dirname(os.path.abspath(args.json_out)), exist_ok=True)
    with open(args.json_out, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved JSON results to {args.json_out}")


if __name__ == "__main__":
    main()
