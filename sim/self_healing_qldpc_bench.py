#!/usr/bin/env python3
"""
self_healing_qldpc_bench.py -- Stim + BP+OSD memory experiments for the Gross [[144,12,12]]
and Two-Gross [[288,12,18]] bivariate bicycle codes with 0-5 dead data qubits.

Per configuration:
  1. Build H_X = [A | B], H_Z = [B^T | A^T] from the published polynomials (Bravyi et al.,
     Nature 2024) and check k = 12 by GF(2) rank.  This script indexes the Gross code with
     ell = 6, m = 12; lean/QuantumJIT/QEC.lean uses ell = 12, m = 6 (the same code up to
     relabelling).
  2. Delete the dead data qubits and merge the affected checks (left-kernel computation).
     The result is a subsystem code with |D| gauge qubits; its distance is NOT computed.
  3. Ask OR-Tools CP-SAT for a collision-free, CSS-commuting CNOT schedule twice: with the
     two qubit blocks interleaved inside every check ("good"), and constrained to finish one
     block before starting the other ("bad").
  4. Sample 4 rounds of Z-basis memory in Stim and decode with `ldpc` BpOsdDecoder
     (min-sum BP, 30 iterations, OSD-CS).

Caveats that apply to every number this script produces:
  * "bad" is a solver-enforced near-worst case, not a schedule anyone uses.  The published
    depth-7 schedule of Bravyi et al. is the meaningful baseline and is not simulated.
  * 4 rounds only (distance 12 / 18 codes), Z memory only, no idle noise.
  * Each merged weight-10+ check is measured by one abstract ancilla coupled to all its data
    qubits; no device connectivity is modelled.
  * 2,000-3,000 shots per point.  At p <= 0.003 nearly every point has zero failures in both
    arms; only p = 0.005 separates them, and there BP converges on a minority of shots.
  * CP-SAT is unseeded and multi-threaded, so schedules and counts are not bit-reproducible.
    The schedules are not exported to, or checked by, Lean.

Output: results/self_healing_qldpc.json (about an hour).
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

import numpy as np
import ortools
import stim
from ldpc import BpOsdDecoder
from ortools.sat.python import cp_model
from scipy import sparse
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401


# ==============================================================================
# 1. EXACT GF(2) LINEAR ALGEBRA & BIVARIATE BICYCLE qLDPC CONSTRUCTION
# ==============================================================================

def shift_mat(size: int, power: int) -> np.ndarray:
    M = np.zeros((size, size), dtype=np.uint8)
    for i in range(size):
        M[i, (i + power) % size] = 1
    return M


def gf2_rref(mat: np.ndarray) -> Tuple[np.ndarray, List[int]]:
    """Reduced row echelon form over GF(2). Returns (R, pivot_cols)."""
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


def gf2_solve_row_combination(A: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Solve u @ A = b (mod 2) for row vector u (returns 1D uint8 array of len A.shape[0])."""
    # Equivalent to A.T @ u.T = b.T
    m_rows, n_cols = A.shape
    aug = np.hstack([A.T.copy().astype(np.uint8), b.reshape(n_cols, 1).astype(np.uint8)])
    R, pivs = gf2_rref(aug)
    assert m_rows not in pivs, "Linear system u @ A = b has no solution over GF(2)!"
    u = np.zeros(m_rows, dtype=np.uint8)
    for row_i, pc in enumerate(pivs):
        u[pc] = R[row_i, m_rows]
    assert np.array_equal((u @ A) % 2, b % 2)
    return u


def css_logical_basis(hx: np.ndarray, hz: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Compute conjugate logical bases (X_L, Z_L) satisfying:
       hx @ Z_L.T = 0, hz @ X_L.T = 0, X_L @ Z_L.T = I_k (mod 2).
    """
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
    assert xl.shape[0] == k
    comm = (xl @ zl.T) % 2
    aug = np.hstack([comm, np.eye(k, dtype=np.uint8)])
    aug_rref, pivs = gf2_rref(aug)
    assert len(pivs) == k
    xl_paired = (aug_rref[:, k:] @ xl) % 2

    assert np.all((hx @ zl.T) % 2 == 0)
    assert np.all((hz @ xl_paired.T) % 2 == 0)
    assert np.array_equal((xl_paired @ zl.T) % 2, np.eye(k, dtype=np.uint8))
    return xl_paired, zl


def build_bb_code(
    name: str,
    ell: int,
    m: int,
    a_powers: Sequence[Tuple[int, int]],
    b_powers: Sequence[Tuple[int, int]],
    a_poly_str: str,
    b_poly_str: str,
    nominal_d: int,
    expected_rank: int,
    expected_k: int,
) -> Dict[str, object]:
    """Construct exact Bivariate Bicycle CSS code H_X = [A | B], H_Z = [B^T | A^T]."""
    def mono(xp: int, yp: int) -> np.ndarray:
        return np.kron(shift_mat(ell, xp), shift_mat(m, yp))

    A = sum(mono(xp, yp) for xp, yp in a_powers) % 2
    B = sum(mono(xp, yp) for xp, yp in b_powers) % 2
    hx = np.hstack([A, B]).astype(np.uint8)
    hz = np.hstack([B.T, A.T]).astype(np.uint8)

    comm_zero = bool(np.all((hx @ hz.T) % 2 == 0))
    rx = gf2_rank(hx)
    rz = gf2_rank(hz)
    n = hx.shape[1]
    k = n - rx - rz
    assert comm_zero, f"{name}: H_X H_Z^T != 0!"
    assert rx == expected_rank and rz == expected_rank and k == expected_k, (
        f"{name}: expected rank={expected_rank}, k={expected_k}, got rx={rx}, rz={rz}, k={k}"
    )

    xl, zl = css_logical_basis(hx, hz)
    return {
        "name": name,
        "ell": ell,
        "m": m,
        "left_size": ell * m,
        "n": n,
        "k": k,
        "nominal_d": nominal_d,
        "rank_hx": rx,
        "rank_hz": rz,
        "css_commutes": comm_zero,
        "A_poly": a_poly_str,
        "B_poly": b_poly_str,
        "hx": hx,
        "hz": hz,
        "xl": xl,
        "zl": zl,
    }


# ==============================================================================
# 2. AUTOMATED MULTI-DEFECT GF(2) SELF-HEALING SURGERY
# ==============================================================================

def _heal_single_parity_matrix(H: np.ndarray, dead_list: List[int], keep_cols: List[int]) -> Tuple[np.ndarray, int, int]:
    """Eliminate dead columns D from parity-check matrix H via exact connected-component
    GF(2) left-kernel super-stabilizer merging + greedy pairwise weight reduction.
    Returns (H_healed, num_healthy_checks, num_super_stabilizers).
    """
    healthy_rows: List[np.ndarray] = []
    touched_rows: List[int] = []
    for i in range(H.shape[0]):
        if dead_list and np.any(H[i, dead_list]):
            touched_rows.append(i)
        else:
            healthy_rows.append(H[i, keep_cols].copy())

    if not touched_rows:
        return np.array(healthy_rows, dtype=np.uint8), len(healthy_rows), 0

    # Partition touched checks into connected components via shared dead qubits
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
        T = H[np.ix_(comp, comp_dead)]  # |comp| x |comp_dead|
        ker = gf2_nullspace(T.T)        # basis of {u : u^T T = 0 mod 2}
        comp_supers = [(u @ H[comp][:, keep_cols]) % 2 for u in ker]

        # Greedy pairwise weight reduction to keep super-stabilizers as sparse as possible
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
        # Drop any zero rows (if redundant)
        for v in comp_supers:
            if np.any(v):
                super_rows.append(v.astype(np.uint8))

    H_new = np.array(healthy_rows + super_rows, dtype=np.uint8)
    return H_new, len(healthy_rows), len(super_rows)


def apply_multidefect_surgery(base_code: Dict[str, object], dead_qubits: Sequence[int]) -> Dict[str, object]:
    """Perform exact GF(2) multi-defect surgery on base_code for arbitrary dead_qubits D.
    Guarantees H_X' (H_Z')^T = 0 (mod 2) and projects all 12 original protected logical
    operators cleanly onto live qubits V \\ D (orthogonal to the |D| local gauge modes).
    """
    hx_orig: np.ndarray = base_code["hx"]
    hz_orig: np.ndarray = base_code["hz"]
    xl_orig: np.ndarray = base_code["xl"]
    zl_orig: np.ndarray = base_code["zl"]
    n_orig = hx_orig.shape[1]
    left_size = int(base_code["left_size"])

    dead_list = sorted(set(int(q) for q in dead_qubits))
    keep_cols = [j for j in range(n_orig) if j not in set(dead_list)]
    is_left = [j < left_size for j in keep_cols]

    hx_new, hx_healthy, hx_supers = _heal_single_parity_matrix(hx_orig, dead_list, keep_cols)
    hz_new, hz_healthy, hz_supers = _heal_single_parity_matrix(hz_orig, dead_list, keep_cols)

    assert np.all((hx_new @ hz_new.T) % 2 == 0), "Surgery broke exact CSS commutation H_X' H_Z'^T = 0!"
    rx = gf2_rank(hx_new)
    rz = gf2_rank(hz_new)
    n_new = len(keep_cols)
    k_total = n_new - rx - rz

    # Project all k_orig=12 protected logical Z_L and X_L onto live qubits V \ D
    # by adding rows of H_Z (resp. H_X) to cancel dead columns D.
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
            assert not np.any(z_clean[dead_list])
            zl_rows.append(z_clean[keep_cols])
        zl_proj = np.array(zl_rows, dtype=np.uint8)

        xl_rows = []
        for row in xl_orig:
            u = gf2_solve_row_combination(hx_D, row[dead_list])
            x_clean = (row ^ ((u @ hx_orig) % 2)) % 2
            assert not np.any(x_clean[dead_list])
            xl_rows.append(x_clean[keep_cols])
        xl_proj = np.array(xl_rows, dtype=np.uint8)

    k_prot = zl_proj.shape[0]
    assert np.all((hx_new @ zl_proj.T) % 2 == 0), "Projected Z_L fails to commute with H_X'!"
    assert np.all((hz_new @ xl_proj.T) % 2 == 0), "Projected X_L fails to commute with H_Z'!"
    assert np.array_equal((xl_proj @ zl_proj.T) % 2, np.eye(k_prot, dtype=np.uint8)), (
        "Projected protected logicals fail canonical symplectic pairing X_L' Z_L'^T = I_12!"
    )

    # Check weight histograms
    x_weights = Counter(int(np.sum(r)) for r in hx_new)
    z_weights = Counter(int(np.sum(r)) for r in hz_new)

    return {
        "dead_qubits": dead_list,
        "num_dead": len(dead_list),
        "dropout_pct": round(100.0 * len(dead_list) / n_orig, 2),
        "keep_cols": keep_cols,
        "is_left": is_left,
        "n_orig": n_orig,
        "n_live": n_new,
        "rank_hx": rx,
        "rank_hz": rz,
        "k_total_surviving": k_total,
        "k_protected_logical": k_prot,
        "k_local_gauge": k_total - k_prot,
        "css_commutes": True,
        "hx_healthy_count": hx_healthy,
        "hx_super_count": hx_supers,
        "hz_healthy_count": hz_healthy,
        "hz_super_count": hz_supers,
        "x_check_weight_dist": {str(k): int(v) for k, v in sorted(x_weights.items())},
        "z_check_weight_dist": {str(k): int(v) for k, v in sorted(z_weights.items())},
        "hx": hx_new,
        "hz": hz_new,
        "xl": xl_proj,
        "zl": zl_proj,
    }


# ==============================================================================
# 3. EXACT GOOGLE OR-TOOLS CP-SAT CONFLICT-FREE PARALLEL CNOT SCHEDULER
# ==============================================================================

def verify_schedule_exact(
    hx: np.ndarray,
    hz: np.ndarray,
    is_left: List[bool],
    layers: List[List[Tuple[str, int, int]]],
) -> Dict[str, object]:
    """Independently verify zero collisions, exact CSS crossing parity, and hook spectrum."""
    n_x, n_data = hx.shape
    n_z = hz.shape[0]
    tx_map: Dict[Tuple[int, int], int] = {}
    tz_map: Dict[Tuple[int, int], int] = {}
    collisions = 0

    for t, layer in enumerate(layers):
        seen_data: Set[int] = set()
        seen_x: Set[int] = set()
        seen_z: Set[int] = set()
        for kind, ci, dq in layer:
            if dq in seen_data:
                collisions += 1
            seen_data.add(dq)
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

    assert len(tx_map) == int(np.sum(hx)), "Missing X-check CNOTs in schedule!"
    assert len(tz_map) == int(np.sum(hz)), "Missing Z-check CNOTs in schedule!"

    # Check exact CSS commutation crossing parity on every overlapping (X, Z) pair
    css_violations = 0
    ov = hx.astype(np.int32) @ hz.astype(np.int32).T
    xs, zs = np.nonzero(ov)
    for cx, cz in zip(xs, zs):
        cx, cz = int(cx), int(cz)
        shared = list(np.flatnonzero(hx[cx] & hz[cz]))
        crossings = sum(1 for q in shared if tx_map[(cx, q)] < tz_map[(cz, q)])
        if crossings % 2 != 0:
            css_violations += 1

    # Audit mid-cycle X-check hook propagation (pure-block weight >= 3 hooks)
    pure_blk_w3_x = 0
    max_single_blk_x = 0
    for cx in range(n_x):
        qs = list(np.flatnonzero(hx[cx]))
        seq = sorted(qs, key=lambda q: tx_map[(cx, q)])
        for cut in range(1, len(seq)):
            rem = seq[cut:]
            pre = seq[:cut]
            eff = rem if len(rem) <= len(pre) else pre
            l_cnt = sum(1 for q in eff if is_left[q])
            r_cnt = len(eff) - l_cnt
            if max(l_cnt, r_cnt) > max_single_blk_x:
                max_single_blk_x = max(l_cnt, r_cnt)
            if (l_cnt == 0 or r_cnt == 0) and len(eff) >= 3:
                pure_blk_w3_x += 1

    return {
        "cycle_depth_T": len(layers),
        "total_cnots": len(tx_map) + len(tz_map),
        "qubit_collisions": collisions,
        "css_commutation_violations": css_violations,
        "x_check_pure_block_hooks_w3plus": pure_blk_w3_x,
        "x_check_max_single_block_hook": max_single_blk_x,
    }


def _try_cpsat_at_depth(
    hx: np.ndarray,
    hz: np.ndarray,
    is_left: List[bool],
    T_try: int,
    mode: str,
    max_time: float,
    workers: int = 8,
) -> Tuple[Optional[List[List[Tuple[str, int, int]]]], str, float, int]:
    """Solve exact CP-SAT model for a given depth T_try and mode ('good' or 'bad')."""
    t0 = time.perf_counter()
    model = cp_model.CpModel()
    n_x, n_data = hx.shape
    n_z = hz.shape[0]
    tx: Dict[Tuple[int, int], cp_model.IntVar] = {}
    tz: Dict[Tuple[int, int], cp_model.IntVar] = {}
    soft_penalties: List[cp_model.IntVar] = []

    even_dom = [t for t in range(T_try) if t % 2 == 0]
    odd_dom = [t for t in range(T_try) if t % 2 == 1]

    def add_check_vars(H: np.ndarray, store: Dict[Tuple[int, int], cp_model.IntVar], kind_phase: int, prefix: str) -> None:
        for i in range(H.shape[0]):
            qs = list(np.flatnonzero(H[i]))
            l_qs = [q for q in qs if is_left[q]]
            r_qs = [q for q in qs if not is_left[q]]
            vars_i: List[cp_model.IntVar] = []

            if mode == "good":
                # Strict alternating L/R parity when feasible at T_try:
                # Healthy checks (w<=6): symmetry-broken X=(L even, R odd), Z=(L odd, R even).
                # Super-stabilizers (w>6): orient larger block on even slots; if max(nL, nR) > len(even_dom)
                # (highly imbalanced overlapping cluster), minimize L/R parity violations softly so
                # minority-block qubits still interleave maximally inside compact depth T!
                if len(qs) <= 6:
                    ph = kind_phase
                    use_strict = (len(l_qs) <= (len(even_dom) if ph == 0 else len(odd_dom))) and (
                        len(r_qs) <= (len(odd_dom) if ph == 0 else len(even_dom))
                    )
                else:
                    ph = 0 if len(l_qs) >= len(r_qs) else 1
                    use_strict = (max(len(l_qs), len(r_qs)) <= len(even_dom)) and (
                        min(len(l_qs), len(r_qs)) <= len(odd_dom)
                    )

                if use_strict:
                    for q in qs:
                        want_even = (ph == 0) if is_left[q] else (ph == 1)
                        dom = even_dom if want_even else odd_dom
                        v = model.NewIntVarFromDomain(cp_model.Domain.FromValues(dom), f"{prefix}_{i}_{q}")
                        store[(i, q)] = v
                        vars_i.append(v)
                else:
                    # Soft parity interleaving for heavily imbalanced overlapping super-stabilizers
                    for q in qs:
                        v = model.NewIntVar(0, T_try - 1, f"{prefix}_{i}_{q}")
                        store[(i, q)] = v
                        vars_i.append(v)
                        p = model.NewBoolVar(f"p_{prefix}_{i}_{q}")
                        half = model.NewIntVar(0, T_try // 2, f"h_{prefix}_{i}_{q}")
                        model.Add(v == 2 * half + p)
                        want_odd = 0 if ((ph == 0) if is_left[q] else (ph == 1)) else 1
                        viol = model.NewBoolVar(f"v_{prefix}_{i}_{q}")
                        if want_odd == 0:
                            model.Add(p == 0).OnlyEnforceIf(viol.Not())
                            model.Add(p == 1).OnlyEnforceIf(viol)
                        else:
                            model.Add(p == 1).OnlyEnforceIf(viol.Not())
                            model.Add(p == 0).OnlyEnforceIf(viol)
                        soft_penalties.append(viol)
            else:
                # BAD baseline: block-grouped (all L qubits strictly before all R qubits for every check!)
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

    # Data-qubit collision-free constraint (across BOTH X and Z checks!)
    for q in range(n_data):
        dvars = [tx[(i, q)] for i in np.flatnonzero(hx[:, q])] + [tz[(j, q)] for j in np.flatnonzero(hz[:, q])]
        if len(dvars) > 1:
            model.AddAllDifferent(dvars)

    # Exact CSS commutation preservation: even crossing parity on every overlapping (X, Z) pair
    ov = hx.astype(np.int32) @ hz.astype(np.int32).T
    xs, zs = np.nonzero(ov)
    for cx, cz in zip(xs, zs):
        cx, cz = int(cx), int(cz)
        shared = list(np.flatnonzero(hx[cx] & hz[cz]))
        assert len(shared) % 2 == 0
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

    if soft_penalties:
        model.Minimize(sum(soft_penalties))

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = max_time
    solver.parameters.num_search_workers = workers
    status = solver.Solve(model)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    st_name = solver.StatusName(status)

    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, st_name, dt_ms, -1

    layers: List[List[Tuple[str, int, int]]] = [[] for _ in range(T_try)]
    for (cx, q), v in tx.items():
        layers[solver.Value(v)].append(("X", cx, q))
    for (cz, q), v in tz.items():
        layers[solver.Value(v)].append(("Z", cz, q))
    pen_val = int(solver.Value(sum(soft_penalties))) if soft_penalties else 0
    return layers, st_name, dt_ms, pen_val


def synthesize_cpsat_schedule(
    hx: np.ndarray,
    hz: np.ndarray,
    is_left: List[bool],
    mode: str,
    max_time_per_try: float = 10.0,
    workers: int = 8,
) -> Dict[str, object]:
    """Find minimum feasible cycle depth T via Google OR-Tools CP-SAT."""
    max_check_w = max(int(np.max(np.sum(hx, axis=1))), int(np.max(np.sum(hz, axis=1))))
    max_data_deg = int(np.max(np.sum(hx, axis=0) + np.sum(hz, axis=0)))
    t_lb = max(max_check_w, max_data_deg)

    if mode == "good":
        # Tight lower bound for strict L/R parity across weight-6 and balanced weight-10 supers
        t_start = max(7, t_lb)
        if max_check_w == 10:
            t_start = max(t_start, 11)
        elif max_check_w > 10:
            t_start = max(t_start, max_check_w)
    else:
        # Block-grouped L-then-R needs slightly larger T on healthy codes (e.g. 8-12)
        t_start = max(8, t_lb)
        if max_check_w == 10:
            t_start = max(t_start, 11)

    t_total_start = time.perf_counter()
    proven_infeasible: List[int] = []
    # For Healthy GOOD, explicitly also test T=6 to prove depth-6 infeasibility!
    if mode == "good" and max_check_w == 6:
        _, st6, dt6, _ = _try_cpsat_at_depth(hx, hz, is_left, 6, mode="good", max_time=3.0, workers=workers)
        if st6 == "INFEASIBLE":
            proven_infeasible.append(6)

    for T_try in range(t_start, t_start + 8):
        layers, st_name, dt_ms, pen_val = _try_cpsat_at_depth(
            hx, hz, is_left, T_try, mode=mode, max_time=max_time_per_try, workers=workers
        )
        if layers is not None:
            audit = verify_schedule_exact(hx, hz, is_left, layers)
            assert audit["qubit_collisions"] == 0, "CP-SAT schedule had qubit collisions!"
            assert audit["css_commutation_violations"] == 0, "CP-SAT schedule had CSS violations!"
            return {
                "mode": mode,
                "status": st_name,
                "cycle_depth_T": T_try,
                "cpsat_solve_ms": round(dt_ms, 2),
                "total_search_ms": round((time.perf_counter() - t_total_start) * 1000.0, 2),
                "proven_infeasible_depths": proven_infeasible,
                "soft_parity_violations": pen_val,
                "layers": layers,
                "audit": audit,
            }
        if st_name == "INFEASIBLE":
            proven_infeasible.append(T_try)

    raise RuntimeError(f"CP-SAT failed to find {mode} schedule in T={t_start}..{t_start+7}!")


# ==============================================================================
# 4. FAULT-TOLERANT STIM CIRCUIT CONSTRUCTION & PARALLEL BP+OSD DECODING
# ==============================================================================

def build_stim_memory_circuit(
    hx: np.ndarray,
    hz: np.ndarray,
    zl: np.ndarray,
    layers: List[List[Tuple[str, int, int]]],
    rounds: int,
    p: float,
) -> stim.Circuit:
    """Build exact circuit-level noisy Z-memory Stim circuit executing the CP-SAT
    simultaneous parallel X+Z CNOT layers, with circuit-level depolarizing noise p.
    """
    n_data = hx.shape[1]
    n_x = hx.shape[0]
    n_z = hz.shape[0]
    k_log = zl.shape[0]

    data_qs = list(range(n_data))
    z_ancs = [n_data + i for i in range(n_z)]
    x_ancs = [n_data + n_z + i for i in range(n_x)]
    all_ancs = z_ancs + x_ancs
    num_a = len(all_ancs)

    circ = stim.Circuit()
    circ.append("R", data_qs)
    circ.append("R", all_ancs)
    circ.append("TICK")

    for rd in range(rounds):
        circ.append("H", x_ancs)
        if p > 0:
            circ.append("DEPOLARIZE1", x_ancs, p)
        circ.append("TICK")

        for layer in layers:
            if not layer:
                continue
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

        circ.append("H", x_ancs)
        if p > 0:
            circ.append("DEPOLARIZE1", x_ancs, p)
        circ.append("TICK")

        if p > 0:
            circ.append("X_ERROR", all_ancs, p)
        circ.append("MR", all_ancs)
        if p > 0:
            circ.append("X_ERROR", all_ancs, p)

        # Z-memory detectors (Z-ancillas detect all X-errors including X-ancilla hooks!)
        for i in range(n_z):
            rec_now = -(num_a - i)
            if rd == 0:
                circ.append("DETECTOR", [stim.target_rec(rec_now)])
            else:
                circ.append("DETECTOR", [stim.target_rec(rec_now), stim.target_rec(rec_now - num_a)])
        circ.append("TICK")

    if p > 0:
        circ.append("X_ERROR", data_qs, p)
    circ.append("M", data_qs)

    for i in range(n_z):
        targs = [stim.target_rec(-(n_data + num_a - i))]
        for dq in np.flatnonzero(hz[i]):
            targs.append(stim.target_rec(-(n_data - int(dq))))
        circ.append("DETECTOR", targs)

    for ell_i in range(k_log):
        obs_targs = [stim.target_rec(-(n_data - int(dq))) for dq in np.flatnonzero(zl[ell_i])]
        circ.append("OBSERVABLE_INCLUDE", obs_targs, ell_i)

    return circ


def analyze_dem_spectrum(dem: stim.DetectorErrorModel) -> Dict[str, object]:
    deg_counts: Counter[int] = Counter()
    obs_flip = 0
    total = 0
    max_deg = 0
    for inst in dem.flattened():
        if inst.type == "error":
            total += 1
            targs = inst.targets_copy()
            d_cnt = sum(1 for t in targs if t.is_relative_detector_id())
            o_cnt = sum(1 for t in targs if t.is_logical_observable_id())
            deg_counts[d_cnt] += 1
            if d_cnt > max_deg:
                max_deg = d_cnt
            if o_cnt > 0:
                obs_flip += 1
    return {
        "num_detectors": dem.num_detectors,
        "num_observables": dem.num_observables,
        "dem_total_mechanisms": total,
        "dem_obs_flipping_mechanisms": obs_flip,
        "dem_max_hyperedge_degree": max_deg,
        "dem_deg_ge4_mechanisms": sum(v for k, v in deg_counts.items() if k >= 4),
        "dem_deg_ge6_mechanisms": sum(v for k, v in deg_counts.items() if k >= 6),
        "dem_degree_histogram": {str(k): int(v) for k, v in sorted(deg_counts.items())},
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
    """Worker process for parallel BpOsdDecoder decoding of a syndrome chunk."""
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


def run_bposd_benchmark_point(
    circ: stim.Circuit,
    shots: int,
    seed: int,
    bp_max_iter: int,
    osd_method: str,
    osd_order: int,
    executor: ProcessPoolExecutor,
    workers: int,
) -> Dict[str, object]:
    t0 = time.perf_counter()
    dem = circ.detector_error_model(flatten_loops=True)
    H, O, probs = dem_to_bposd_matrices(dem)
    sampler = circ.compile_detector_sampler(seed=seed)
    dets, obs = sampler.sample(shots, separate_observables=True)
    dets_u8 = dets.astype(np.uint8)
    obs_u8 = obs.astype(np.uint8)

    # Split shots across CPU workers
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
        "decode_sec": round(elapsed_s, 2),
    }


# ==============================================================================
# 5. MAIN BENCHMARK ORCHESTRATOR
# ==============================================================================

def main() -> None:
    parser = argparse.ArgumentParser(
        description="Self-Healing 144q Gross & 288q Two-Gross qLDPC Compiler (CP-SAT + Stim + BP+OSD)"
    )
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--gross-shots", type=int, default=3000)
    parser.add_argument("--twogross-shots", type=int, default=2000)
    parser.add_argument("--gross-osd-order", type=int, default=5)
    parser.add_argument("--twogross-osd-order", type=int, default=4)
    parser.add_argument("--osd-method", type=str, default="OSD_CS")
    parser.add_argument("--bp-max-iter", type=int, default=30)
    parser.add_argument("--workers", type=int, default=min(8, os.cpu_count() or 4))
    parser.add_argument("--seed", type=int, default=20261219)
    parser.add_argument("--json-out", type=str, default=str(RESULTS_DIR / "self_healing_qldpc.json"))
    args = parser.parse_args()

    t_global = time.perf_counter()
    ps = [0.001, 0.002, 0.003, 0.005]

    print("=" * 112)
    print("  MOONSHOT PILLAR B — SELF-HEALING 144q GROSS & 288q TWO-GROSS qLDPC COMPILER")
    print("  GF(2) Multi-Defect Surgery + Google OR-Tools CP-SAT Parallel Scheduler + Stim + Real BP+OSD (OSD-CS)")
    print("=" * 112)

    gross = build_bb_code(
        name="IBM_Gross_144_12_12",
        ell=6, m=12,
        a_powers=[(3, 0), (0, 1), (0, 2)],
        b_powers=[(0, 3), (1, 0), (2, 0)],
        a_poly_str="x^3 + y + y^2",
        b_poly_str="y^3 + x + x^2",
        nominal_d=12,
        expected_rank=66,
        expected_k=12,
    )
    twogross = build_bb_code(
        name="IBM_TwoGross_288_12_18",
        ell=12, m=12,
        a_powers=[(3, 0), (0, 2), (0, 7)],
        b_powers=[(0, 3), (1, 0), (2, 0)],
        a_poly_str="x^3 + y^2 + y^7",
        b_poly_str="y^3 + x + x^2",
        nominal_d=18,
        expected_rank=138,
        expected_k=12,
    )

    print(
        f"  [Algebraic OK] Gross [[144,12,12]]:     n={gross['n']}, k={gross['k']}, "
        f"rank(H_X)={gross['rank_hx']}, rank(H_Z)={gross['rank_hz']}, H_X H_Z^T = 0: {gross['css_commutes']}"
    )
    print(
        f"  [Algebraic OK] Two-Gross [[288,12,18]]: n={twogross['n']}, k={twogross['k']}, "
        f"rank(H_X)={twogross['rank_hx']}, rank(H_Z)={twogross['rank_hz']}, H_X H_Z^T = 0: {twogross['css_commutes']}"
    )

    # Full benchmark suite:
    #   Gross:     Healthy, Dead-1, Dead-2, Dead-3, Dead-5 (3.47% dropout, incl. overlapping cluster!)
    #   Two-Gross: Healthy, Dead-1, Dead-3, Dead-5
    suite = [
        ("gross_healthy",    gross,    [],                    args.gross_shots,    args.gross_osd_order),
        ("gross_dead1",      gross,    [0],                   args.gross_shots,    args.gross_osd_order),
        ("gross_dead2",      gross,    [0, 39],               args.gross_shots,    args.gross_osd_order),
        ("gross_dead3",      gross,    [0, 29, 95],           args.gross_shots,    args.gross_osd_order),
        ("gross_dead5",      gross,    [0, 25, 52, 85, 121],  args.gross_shots,    args.gross_osd_order),
        ("twogross_healthy", twogross, [],                    args.twogross_shots, args.twogross_osd_order),
        ("twogross_dead1",   twogross, [0],                   args.twogross_shots, args.twogross_osd_order),
        ("twogross_dead3",   twogross, [0, 65, 199],          args.twogross_shots, args.twogross_osd_order),
        ("twogross_dead5",   twogross, [0, 41, 98, 165, 241], args.twogross_shots, args.twogross_osd_order),
    ]

    results_configs: Dict[str, object] = {}
    all_sim_points: List[Dict[str, object]] = []
    seed_ctr = args.seed

    print("\n" + "=" * 112)
    print("  STAGE 1: AUTOMATED GF(2) MULTI-DEFECT SURGERY + GOOGLE OR-TOOLS CP-SAT PARALLEL SCHEDULING")
    print("=" * 112)
    print(
        f"{'Config':<18} | {'Drop%':>5} | {'n_live':>6} | {'k_tot (L+G)':>11} | "
        f"{'GOOD T (ms)':>13} | {'BAD T (ms)':>13} | {'GOOD Deg>=6':>11} | {'BAD Deg>=6':>10} | {'CSS Viol':>8}"
    )
    print("-" * 112)

    built_schedules: Dict[str, Tuple[Dict[str, object], Dict[str, object], Dict[str, object], int, int]] = {}
    for cfg_name, base_code, dead_qs, shots, osd_order in suite:
        surg = apply_multidefect_surgery(base_code, dead_qs)
        sched_good = synthesize_cpsat_schedule(
            surg["hx"], surg["hz"], surg["is_left"], mode="good", max_time_per_try=12.0, workers=args.workers
        )
        sched_bad = synthesize_cpsat_schedule(
            surg["hx"], surg["hz"], surg["is_left"], mode="bad", max_time_per_try=12.0, workers=args.workers
        )

        # Verify DEM determinism & hook hyperedge spectrum at p=0.002
        circ_g_ref = build_stim_memory_circuit(
            surg["hx"], surg["hz"], surg["zl"], sched_good["layers"], rounds=args.rounds, p=0.002
        )
        dem_g_ref = analyze_dem_spectrum(circ_g_ref.detector_error_model(flatten_loops=True))

        circ_b_ref = build_stim_memory_circuit(
            surg["hx"], surg["hz"], surg["zl"], sched_bad["layers"], rounds=args.rounds, p=0.002
        )
        dem_b_ref = analyze_dem_spectrum(circ_b_ref.detector_error_model(flatten_loops=True))

        css_v = sched_good["audit"]["css_commutation_violations"] + sched_bad["audit"]["css_commutation_violations"]
        print(
            f"{cfg_name:<18} | {surg['dropout_pct']:>4.2f}% | {surg['n_live']:>6d} | "
            f"{surg['k_total_surviving']:>2d} ({surg['k_protected_logical']:>2d}+{surg['k_local_gauge']:>1d})  | "
            f"T={sched_good['cycle_depth_T']:>2d} ({sched_good['cpsat_solve_ms']:>5.0f}ms) | "
            f"T={sched_bad['cycle_depth_T']:>2d} ({sched_bad['cpsat_solve_ms']:>5.0f}ms) | "
            f"{dem_g_ref['dem_deg_ge6_mechanisms']:>11d} | {dem_b_ref['dem_deg_ge6_mechanisms']:>10d} | {css_v:>8d}"
        )

        built_schedules[cfg_name] = (surg, sched_good, sched_bad, shots, osd_order)
        results_configs[cfg_name] = {
            "code_family": base_code["name"],
            "dead_qubits": surg["dead_qubits"],
            "num_dead": surg["num_dead"],
            "dropout_pct": surg["dropout_pct"],
            "n_orig": surg["n_orig"],
            "n_live": surg["n_live"],
            "rank_hx": surg["rank_hx"],
            "rank_hz": surg["rank_hz"],
            "k_total_surviving": surg["k_total_surviving"],
            "k_protected_logical": surg["k_protected_logical"],
            "k_local_gauge": surg["k_local_gauge"],
            "css_commutes": surg["css_commutes"],
            "hx_healthy_count": surg["hx_healthy_count"],
            "hx_super_count": surg["hx_super_count"],
            "hz_healthy_count": surg["hz_healthy_count"],
            "hz_super_count": surg["hz_super_count"],
            "x_check_weight_dist": surg["x_check_weight_dist"],
            "z_check_weight_dist": surg["z_check_weight_dist"],
            "cpsat_good": {
                "status": sched_good["status"],
                "cycle_depth_T": sched_good["cycle_depth_T"],
                "cpsat_solve_ms": sched_good["cpsat_solve_ms"],
                "total_search_ms": sched_good["total_search_ms"],
                "proven_infeasible_depths": sched_good["proven_infeasible_depths"],
                "soft_parity_violations": sched_good["soft_parity_violations"],
                "audit": sched_good["audit"],
                "dem_p002": dem_g_ref,
            },
            "cpsat_bad": {
                "status": sched_bad["status"],
                "cycle_depth_T": sched_bad["cycle_depth_T"],
                "cpsat_solve_ms": sched_bad["cpsat_solve_ms"],
                "total_search_ms": sched_bad["total_search_ms"],
                "proven_infeasible_depths": sched_bad["proven_infeasible_depths"],
                "soft_parity_violations": sched_bad["soft_parity_violations"],
                "audit": sched_bad["audit"],
                "dem_p002": dem_b_ref,
            },
        }

    print("\n" + "=" * 116)
    print(
        f"  STAGE 2: FAULT-TOLERANT STIM + REAL BP+OSD ({args.osd_method}) DECODING BENCHMARK "
        f"({args.rounds} rounds, workers={args.workers})"
    )
    print("=" * 116)
    print(
        f"{'Config':<18} | {'p':>6} | {'Shots':>5} | {'GOOD BlkLER':>11} | {'GOOD QbtLER':>11} | "
        f"{'BAD BlkLER':>11} | {'BAD QbtLER':>11} | {'BAD/GOOD':>8} | {'Time':>6}"
    )
    print("-" * 116)

    with ProcessPoolExecutor(max_workers=args.workers) as executor:
        for cfg_name, base_code, _, _, _ in suite:
            surg, sched_good, sched_bad, shots, osd_order = built_schedules[cfg_name]
            for p in ps:
                seed_ctr += 1
                circ_g = build_stim_memory_circuit(
                    surg["hx"], surg["hz"], surg["zl"], sched_good["layers"], rounds=args.rounds, p=p
                )
                res_g = run_bposd_benchmark_point(
                    circ_g, shots, seed_ctr, args.bp_max_iter, args.osd_method, osd_order, executor, args.workers
                )

                seed_ctr += 1
                circ_b = build_stim_memory_circuit(
                    surg["hx"], surg["hz"], surg["zl"], sched_bad["layers"], rounds=args.rounds, p=p
                )
                res_b = run_bposd_benchmark_point(
                    circ_b, shots, seed_ctr, args.bp_max_iter, args.osd_method, osd_order, executor, args.workers
                )

                if res_g["block_ler"] > 0:
                    ratio_str = f"{res_b['block_ler'] / res_g['block_ler']:>7.2f}x"
                    ratio_val: Optional[float] = round(res_b["block_ler"] / res_g["block_ler"], 2)
                elif res_b["block_ler"] > 0:
                    ratio_str = "   >inf"
                    ratio_val = None
                else:
                    ratio_str = "   1.00x"
                    ratio_val = 1.0

                dt_pair = res_g["decode_sec"] + res_b["decode_sec"]
                print(
                    f"{cfg_name:<18} | {p:>6.4f} | {shots:>5d} | "
                    f"{res_g['block_ler']:>11.6f} | {res_g['per_logical_qubit_ler']:>11.6f} | "
                    f"{res_b['block_ler']:>11.6f} | {res_b['per_logical_qubit_ler']:>11.6f} | "
                    f"{ratio_str:>8} | {dt_pair:>5.1f}s",
                    flush=True,
                )

                all_sim_points.append({
                    "config": cfg_name,
                    "code_family": base_code["name"],
                    "num_dead": surg["num_dead"],
                    "dropout_pct": surg["dropout_pct"],
                    "rounds": args.rounds,
                    "p": p,
                    "osd_method": args.osd_method,
                    "osd_order": osd_order,
                    "good": res_g,
                    "bad": res_b,
                    "bad_over_good_block_ler": ratio_val,
                })

    elapsed = round(time.perf_counter() - t_global, 2)
    print(f"\nCompleted full Pillar B Self-Healing qLDPC Benchmark in {elapsed:.2f}s.")

    payload = {
        "experiment": "Moonshot Pillar B — Self-Healing 144q Gross & 288q Two-Gross qLDPC Compiler (CP-SAT + BP+OSD)",
        "versions": {
            "stim": stim.__version__,
            "ortools": ortools.__version__,
            "osd_method": args.osd_method,
            "gross_osd_order": args.gross_osd_order,
            "twogross_osd_order": args.twogross_osd_order,
            "bp_max_iter": args.bp_max_iter,
        },
        "rounds": args.rounds,
        "gross_shots": args.gross_shots,
        "twogross_shots": args.twogross_shots,
        "elapsed_sec": elapsed,
        "base_codes": {
            "gross_144": {k: v for k, v in gross.items() if k not in ("hx", "hz", "xl", "zl")},
            "twogross_288": {k: v for k, v in twogross.items() if k not in ("hx", "hz", "xl", "zl")},
        },
        "configs": results_configs,
        "bposd_benchmarks": all_sim_points,
    }

    os.makedirs(os.path.dirname(os.path.abspath(args.json_out)), exist_ok=True)
    with open(args.json_out, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved JSON results to {args.json_out}")


if __name__ == "__main__":
    main()
