#!/usr/bin/env python3
"""
e2e_gridsynth_pipeline.py -- exploratory: Gridsynth (Ross-Selinger) approximation of RZ
rotations, followed by this repo's exact Clifford+T rewrites and routing, with a Lean
"error budget" certificate.

What Lean checks: the exact rewrites and routing around the approximated blocks, and the
rational arithmetic that adds up per-rotation error bounds.

What Lean does NOT check: each per-rotation bound is a HYPOTHESIS of the theorem.  It is
checked only numerically here (float64, up to global phase).  `QuantumJIT.Approx` reasons
over an abstract metric whose triangle inequality and invariance are assumed structure
fields; no matrix-norm instance exists.  So the certificate is a statement of the form "if
each block is within eps_i, the whole circuit is within sum eps_i", not an end-to-end bound.

Circuits are small (91-163 gates).
"""

from __future__ import annotations

import argparse
import json
import math
import os
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

import mpmath
import numpy as np
from pygridsynth.gridsynth import gridsynth_gates

sys.path.insert(0, str(Path(__file__).resolve().parent))
from qiskit_drift_bench import (
    BackendModel,
    Edge,
    PGate,
    canon_edge,
    connected_bfs_nodes,
    is_subgraph_connected,
    load_backend_model,
    lowest_error_path,
    pack_live_edges,
)
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401

# ---------------------------------------------------------------------------
# Stage 1: Exact Ross-Selinger Gridsynth + Spectral-Norm Verification
# ---------------------------------------------------------------------------

_H_MAT = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=complex) / math.sqrt(2.0)
_S_MAT = np.array([[1.0, 0.0], [0.0, 1.0j]], dtype=complex)
_T_MAT = np.array([[1.0, 0.0], [0.0, np.exp(1.0j * math.pi / 4.0)]], dtype=complex)
_X_MAT = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
_Z_MAT = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
_W_MAT = np.exp(1.0j * math.pi / 4.0) * np.eye(2, dtype=complex)

_GATE_MATS = {
    "H": _H_MAT,
    "S": _S_MAT,
    "T": _T_MAT,
    "X": _X_MAT,
    "Z": _Z_MAT,
    "W": _W_MAT,
}


@dataclass
class SynthTemplate:
    label: str
    theta: float
    eps_exp: int  # 5, 7, or 9 representing 10^{-eps_exp}
    raw_string: str
    clifford_t_ops: List[str]  # gates in {"H", "S", "T", "X", "Z"} (left-to-right circuit order)
    t_count: int
    total_gates: int
    spectral_norm_exact: float
    spectral_norm_proj: float
    synth_time_ms: float


_SYNTH_CACHE: Dict[Tuple[str, int], SynthTemplate] = {}


def synthesize_rz_gridsynth(label: str, theta: float, eps_exp: int) -> SynthTemplate:
    """Synthesize RZ(theta) to exact Clifford+T via Ross-Selinger `pygridsynth` and verify
    the exact 2x2 spectral norm `||U_synth - Rz(theta)||_2 <= 10^{-eps_exp}`."""
    key = (label, eps_exp)
    if key in _SYNTH_CACHE:
        return _SYNTH_CACHE[key]

    t0 = time.perf_counter()
    mpmath.mp.dps = max(50, eps_exp * 5)
    seq = gridsynth_gates(mpmath.mpf(f"{theta:.18f}"), mpmath.mpf(f"1e-{eps_exp}"))
    dt_ms = (time.perf_counter() - t0) * 1000.0

    # Verify exact 2x2 matrix with global phase W included
    # In circuit left-to-right order (g0, g1, ...), matrix applied to ket is ... @ g1 @ g0.
    # Reversing `seq` aligns matrix product seq[0] @ seq[1] @ ... with left-to-right circuit order.
    ops_with_w = list(reversed(seq))
    u_full = np.eye(2, dtype=complex)
    for ch in ops_with_w:
        u_full = _GATE_MATS[ch] @ u_full

    rz = np.array(
        [[np.exp(-0.5j * theta), 0.0], [0.0, np.exp(0.5j * theta)]],
        dtype=complex,
    )
    err_exact = float(np.linalg.norm(u_full - rz, 2))

    # Drop unobservable global phase W when lowering to PGate Clifford+T sequence
    ct_ops = [ch for ch in ops_with_w if ch != "W"]
    u_now = np.eye(2, dtype=complex)
    for ch in ct_ops:
        u_now = _GATE_MATS[ch] @ u_now
    tr = np.trace(rz.conj().T @ u_now)
    phi = float(np.angle(tr))
    err_proj = float(np.linalg.norm(u_now * np.exp(-1.0j * phi) - rz, 2))

    eps_val = 10.0 ** (-eps_exp)
    assert err_exact <= eps_val * 1.0001, (
        f"Gridsynth spectral norm violation for {label} at 1e-{eps_exp}: {err_exact} > {eps_val}"
    )
    assert err_proj <= eps_val * 1.0001, (
        f"Gridsynth projective spectral norm violation for {label}: {err_proj} > {eps_val}"
    )

    tmpl = SynthTemplate(
        label=label,
        theta=theta,
        eps_exp=eps_exp,
        raw_string=seq,
        clifford_t_ops=ct_ops,
        t_count=ct_ops.count("T"),
        total_gates=len(ct_ops),
        spectral_norm_exact=err_exact,
        spectral_norm_proj=err_proj,
        synth_time_ms=dt_ms,
    )
    _SYNTH_CACHE[key] = tmpl
    return tmpl


# ---------------------------------------------------------------------------
# Stage 2: Verified Single-Qubit & Local Clifford+T Compression
# ---------------------------------------------------------------------------

@dataclass
class RewriteStep:
    rule: str  # "T_T_S", "S_S_Z", "H_H_ID", "X_X_ID", "Z_Z_ID"
    pos: int
    qubit: int


def compress_single_qubit_verified(
    ops: Sequence[str],
    qubit: int,
) -> Tuple[List[str], List[RewriteStep]]:
    """Run ONLY Lean-verified exact Clifford+T single-qubit rewrites:
    `T·T -> S`, `S·S -> Z`, `H·H -> []`, `X·X -> []`, `Z·Z -> []`,
    and diagonal commutation (`T·S -> S·T`, `T·Z -> Z·T`, `S·Z -> Z·S`, via `p_diag_commute`)
    to expose `T·S·T -> S·T·T -> Z` T-count reductions!
    Every rewrite is backed 1-to-1 by `QuantumJIT.Permuted` theorems and contributes
    ZERO approximation error (`exact_rewrite_zero_cost`)."""
    cur = list(ops)
    steps: List[RewriteStep] = []
    changed = True
    while changed:
        changed = False
        i = 0
        while i + 1 < len(cur):
            a, b = cur[i], cur[i + 1]
            if a == "T" and b == "T":
                cur[i : i + 2] = ["S"]
                steps.append(RewriteStep("T_T_S", i, qubit))
                changed = True
                break
            if a == "S" and b == "S":
                cur[i : i + 2] = ["Z"]
                steps.append(RewriteStep("S_S_Z", i, qubit))
                changed = True
                break
            if a == "H" and b == "H":
                cur[i : i + 2] = []
                steps.append(RewriteStep("H_H_ID", i, qubit))
                changed = True
                break
            if a == "X" and b == "X":
                cur[i : i + 2] = []
                steps.append(RewriteStep("X_X_ID", i, qubit))
                changed = True
                break
            if a == "Z" and b == "Z":
                cur[i : i + 2] = []
                steps.append(RewriteStep("Z_Z_ID", i, qubit))
                changed = True
                break
            # Commute T past S/Z (or S past Z) ONLY when it exposes an immediate T·T or S·S fusion!
            if i + 2 < len(cur):
                c = cur[i + 2]
                if a == "T" and b == "S" and c == "T":
                    cur[i : i + 2] = ["S", "T"]
                    steps.append(RewriteStep("DIAG_T_S", i, qubit))
                    changed = True
                    break
                if a == "T" and b == "Z" and c == "T":
                    cur[i : i + 2] = ["Z", "T"]
                    steps.append(RewriteStep("DIAG_T_Z", i, qubit))
                    changed = True
                    break
                if a == "S" and b == "Z" and c == "S":
                    cur[i : i + 2] = ["Z", "S"]
                    steps.append(RewriteStep("DIAG_S_Z", i, qubit))
                    changed = True
                    break
            i += 1
    return cur, steps


def verify_1q_equivalence(ops_a: Sequence[str], ops_b: Sequence[str]) -> float:
    ua = np.eye(2, dtype=complex)
    for ch in ops_a:
        ua = _GATE_MATS[ch] @ ua
    ub = np.eye(2, dtype=complex)
    for ch in ops_b:
        ub = _GATE_MATS[ch] @ ub
    return float(np.linalg.norm(ua - ub, 2))


# ---------------------------------------------------------------------------
# Continuous-Angle Benchmark Circuit Builders (50q & 127q)
# ---------------------------------------------------------------------------

@dataclass
class LayerSpec:
    kind: str  # "EXACT_CLIFFORD", "SYNTH_RZ", "DEAD_ZZ", "LIVE_ZZ", "DEAD_CX"
    ideal_gates: List[PGate]
    # For SYNTH_RZ:
    qubit: Optional[int] = None
    theta_label: Optional[str] = None
    theta_val: Optional[float] = None
    # Surrounding single-qubit Clifford gates merged into the layer for Stage 2 boundary compression
    prefix_1q: Tuple[str, ...] = ()
    suffix_1q: Tuple[str, ...] = ()


def pick_3_dead_couplers(
    model: BackendModel,
    active_nodes: Sequence[int],
) -> Tuple[List[Edge], Set[Edge]]:
    """Select 3 high-traffic couplers inside `active_nodes` whose removal keeps
    the entire hardware graph connected (mirroring real TLS coupler outages)."""
    node_set = set(active_nodes)
    sub_edges = [e for e in model.undir_edges if e[0] in node_set and e[1] in node_set]
    # Pick well-spaced interior edges (degree >= 2 endpoints)
    deg: Dict[int, int] = {q: 0 for q in range(model.num_qubits)}
    for u, v in model.undir_edges:
        deg[u] += 1
        deg[v] += 1
    candidates = [e for e in sub_edges if deg[e[0]] >= 2 and deg[e[1]] >= 2]
    live = set(model.undir_edges)
    dead: List[Edge] = []
    used_nodes: Set[int] = set()
    # Pick evenly spaced indices across candidates
    step = max(1, len(candidates) // 5)
    order = [candidates[(i * step + 3) % len(candidates)] for i in range(len(candidates))]
    for e in order:
        if len(dead) == 3:
            break
        if e[0] in used_nodes or e[1] in used_nodes:
            continue
        trial = live - {e}
        if is_subgraph_connected(active_nodes, trial):
            live = trial
            dead.append(e)
            used_nodes.add(e[0])
            used_nodes.add(e[1])
    if len(dead) < 3:
        for e in candidates:
            if len(dead) == 3:
                break
            if e in dead:
                continue
            trial = live - {e}
            if is_subgraph_connected(active_nodes, trial):
                live = trial
                dead.append(e)
    assert len(dead) == 3, f"Could not find 3 non-disconnecting dead couplers on {model.name}"
    return dead, live


def build_benchmark_layers(
    bench_kind: str,
    n_active: int,
    model: BackendModel,
    active_nodes: Sequence[int],
    dead_edges: Sequence[Edge],
    live_edges: Set[Edge],
) -> List[LayerSpec]:
    """Construct realistic continuous-angle circuits (Ising Trotter, QAOA, QFT small-angle)
    with explicit entangling gates across live AND dead couplers + continuous RZ rotations."""
    node_set = set(active_nodes)
    active_live = [e for e in sorted(live_edges) if e[0] in node_set and e[1] in node_set]
    layers: List[LayerSpec] = []

    # 1. Initial H layer across active qubits
    init_h = [PGate("H", q) for q in active_nodes[: min(16, n_active)]]
    layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=init_h))

    if bench_kind == "ising_trotter":
        theta_val = 0.137
        theta_lbl = "ising_0137"
        rot_qubits = [q for q in active_nodes[:12]]
        # Schedule live-coupler ZZ(0.137) interactions first (0 SWAPs!), then 3 dead-coupler detours
        n_live_zz = 12 if n_active <= 50 else 20
        for u, v in active_live[:n_live_zz]:
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
            layers.append(
                LayerSpec(
                    kind="SYNTH_RZ",
                    ideal_gates=[
                        PGate("T", v),
                        PGate("RZ", v, angle=theta_val, angle_sym="θ_ising"),
                        PGate("T", v),
                    ],
                    qubit=v,
                    theta_label=theta_lbl,
                    theta_val=theta_val,
                    prefix_1q=("T",),
                    suffix_1q=("T",),
                )
            )
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
        # Dead-coupler ZZ(0.137) interactions (all 3 dead couplers!)
        for u, v in dead_edges:
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
            layers.append(
                LayerSpec(
                    kind="SYNTH_RZ",
                    ideal_gates=[PGate("RZ", v, angle=theta_val, angle_sym="θ_ising")],
                    qubit=v,
                    theta_label=theta_lbl,
                    theta_val=theta_val,
                )
            )
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
        # Transverse-field mixer H · RZ(0.137) · H
        for q in rot_qubits:
            layers.append(
                LayerSpec(
                    kind="SYNTH_RZ",
                    ideal_gates=[PGate("H", q), PGate("RZ", q, angle=theta_val, angle_sym="θ_ising"), PGate("H", q)],
                    qubit=q,
                    theta_label=theta_lbl,
                    theta_val=theta_val,
                    prefix_1q=("H",),
                    suffix_1q=("H",),
                )
            )

    elif bench_kind == "qaoa_042":
        gamma_val = 0.42
        beta_val = 0.27
        # Live-coupler QAOA ZZ(gamma=0.42) + S-frame phase interactions first (0 SWAPs!)
        n_live_zz = 10 if n_active <= 50 else 18
        for u, v in active_live[:n_live_zz]:
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
            layers.append(
                LayerSpec(
                    kind="SYNTH_RZ",
                    ideal_gates=[
                        PGate("S", v),
                        PGate("RZ", v, angle=gamma_val, angle_sym="γ_qaoa"),
                        PGate("S", v),
                    ],
                    qubit=v,
                    theta_label="qaoa_042",
                    theta_val=gamma_val,
                    prefix_1q=("S",),
                    suffix_1q=("S",),
                )
            )
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
        # Dead-coupler QAOA ZZ(gamma=0.42) interactions (all 3 dead couplers!)
        for u, v in dead_edges:
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
            layers.append(
                LayerSpec(
                    kind="SYNTH_RZ",
                    ideal_gates=[PGate("RZ", v, angle=gamma_val, angle_sym="γ_qaoa")],
                    qubit=v,
                    theta_label="qaoa_042",
                    theta_val=gamma_val,
                )
            )
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
        # QAOA X-mixer layer H · RZ(beta=0.27) · H
        for q in active_nodes[: (10 if n_active <= 50 else 16)]:
            layers.append(
                LayerSpec(
                    kind="SYNTH_RZ",
                    ideal_gates=[PGate("H", q), PGate("RZ", q, angle=beta_val, angle_sym="β_qaoa"), PGate("H", q)],
                    qubit=q,
                    theta_label="qaoa_027",
                    theta_val=beta_val,
                    prefix_1q=("H",),
                    suffix_1q=("H",),
                )
            )

    elif bench_kind == "qft_small_angles":
        qft_angles = [
            ("qft_pi16", math.pi / 16.0),
            ("qft_pi32", math.pi / 32.0),
            ("qft_pi64", math.pi / 64.0),
        ]
        n_live_cp = 12 if n_active <= 50 else 21
        for idx, (u, v) in enumerate(active_live[:n_live_cp]):
            lbl, ang = qft_angles[idx % len(qft_angles)]
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
            layers.append(
                LayerSpec(
                    kind="SYNTH_RZ",
                    ideal_gates=[
                        PGate("T", v),
                        PGate("RZ", v, angle=ang, angle_sym=lbl),
                        PGate("T", v),
                    ],
                    qubit=v,
                    theta_label=lbl,
                    theta_val=ang,
                    prefix_1q=("T",),
                    suffix_1q=("T",),
                )
            )
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
        for idx, (u, v) in enumerate(dead_edges):
            lbl, ang = qft_angles[idx % len(qft_angles)]
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
            layers.append(
                LayerSpec(
                    kind="SYNTH_RZ",
                    ideal_gates=[
                        PGate("H", v),
                        PGate("RZ", v, angle=ang, angle_sym=lbl),
                        PGate("H", v),
                    ],
                    qubit=v,
                    theta_label=lbl,
                    theta_val=ang,
                    prefix_1q=("H",),
                    suffix_1q=("H",),
                )
            )
            layers.append(LayerSpec(kind="EXACT_CLIFFORD", ideal_gates=[PGate("CX", u, v)]))
    else:
        raise ValueError(f"Unknown bench_kind: {bench_kind}")

    return layers


# ---------------------------------------------------------------------------
# Stage 3: Verified PCircuitEquivPerm One-Way Routing Around 3 Dead Couplers
# ---------------------------------------------------------------------------

@dataclass
class RoutedSegment:
    kind: str  # "MAPPED_EXACT", "MAPPED_SYNTH", "ONEWAY_CX"
    logical_gates: List[PGate]
    routed_gates: List[PGate]
    swaps_added: List[Tuple[int, int]]
    # Metadata for Lean certificate emission
    template_key: Optional[str] = None
    logical_qubit: Optional[int] = None
    phys_qubit: Optional[int] = None
    path: Optional[List[int]] = None


def route_segments_permuted(
    n_qubits: int,
    live_errors: Dict[Edge, float],
    stage2_segments: Sequence[Tuple[str, List[PGate], Optional[str], Optional[int]]],
) -> Tuple[List[RoutedSegment], List[Tuple[int, int]], List[int]]:
    """Route Stage 2 segments under `PCircuitEquivPerm` (zero return-SWAPs!).
    Whenever a mapped `CX(pu, pv)` sits on a dead or non-adjacent coupler, emits
    `perm_oneway_cx_route` along the lowest-error live path and updates `fwd/inv`."""
    fwd = list(range(n_qubits))
    inv = list(range(n_qubits))
    all_swaps: List[Tuple[int, int]] = []
    out_segs: List[RoutedSegment] = []

    for seg_kind, gates, tmpl_key, log_q in stage2_segments:
        if seg_kind == "SYNTH_OPT":
            assert log_q is not None
            pq = fwd[log_q]
            mapped = [PGate(g.kind, pq) for g in gates]
            out_segs.append(
                RoutedSegment(
                    kind="MAPPED_SYNTH",
                    logical_gates=list(gates),
                    routed_gates=mapped,
                    swaps_added=[],
                    template_key=tmpl_key,
                    logical_qubit=log_q,
                    phys_qubit=pq,
                )
            )
        else:
            # Process exact Clifford gates one-by-one (keeping consecutive live/1Q gates grouped)
            live_buf_log: List[PGate] = []
            live_buf_phys: List[PGate] = []

            def flush_buf() -> None:
                if live_buf_log:
                    out_segs.append(
                        RoutedSegment(
                            kind="MAPPED_EXACT",
                            logical_gates=list(live_buf_log),
                            routed_gates=list(live_buf_phys),
                            swaps_added=[],
                        )
                    )
                    live_buf_log.clear()
                    live_buf_phys.clear()

            for g in gates:
                if g.q2 is None:
                    live_buf_log.append(g)
                    live_buf_phys.append(PGate(g.kind, fwd[g.q1]))
                else:
                    pu, pv = fwd[g.q1], fwd[g.q2]
                    if canon_edge(pu, pv) in live_errors:
                        live_buf_log.append(g)
                        live_buf_phys.append(PGate(g.kind, pu, pv))
                    else:
                        flush_buf()
                        path = lowest_error_path(n_qubits, live_errors, pu, pv)
                        assert path is not None and len(path) >= 3, f"No live path for ({pu}, {pv})"
                        # One-way SWAP chain moves pu -> path[-2], then CX(path[-2], pv)
                        mids_with_start = path[:-1]
                        sw_edges = [(mids_with_start[i], mids_with_start[i + 1]) for i in range(len(mids_with_start) - 1)]
                        routed_cx: List[PGate] = []
                        for sa, sb in sw_edges:
                            routed_cx.extend([PGate("CX", sa, sb), PGate("CX", sb, sa), PGate("CX", sa, sb)])
                            # Apply transposition (sa, sb) to fwd/inv
                            la, lb = inv[sa], inv[sb]
                            inv[sa], inv[sb] = lb, la
                            fwd[la], fwd[lb] = sb, sa
                        routed_cx.append(PGate("CX", path[-2], pv))
                        all_swaps.extend(sw_edges)
                        out_segs.append(
                            RoutedSegment(
                                kind="ONEWAY_CX",
                                logical_gates=[g],
                                routed_gates=routed_cx,
                                swaps_added=sw_edges,
                                path=path,
                            )
                        )
            flush_buf()

    return out_segs, all_swaps, fwd


# ---------------------------------------------------------------------------
# End-to-End Lean 4 Certificate Emitter & Kernel Verifier (Imports EndToEndApprox)
# ---------------------------------------------------------------------------

_OP_CODE = {"H": 0, "S": 1, "T": 2, "X": 3, "Z": 4}


def _fmt_nat_list_chunked(codes: Sequence[int], chunk_sz: int = 32) -> str:
    """Format a List Nat as balanced `++` chunks of <=32 elements to keep Lean AST depth tiny."""
    if not codes:
        return "[]"
    parts = [
        "[" + ", ".join(str(c) for c in codes[i : i + chunk_sz]) + "]"
        for i in range(0, len(codes), chunk_sz)
    ]
    def join_bal(lo: int, hi: int) -> str:
        if hi - lo == 1:
            return parts[lo]
        mid = (lo + hi) // 2
        return f"({join_bal(lo, mid)} ++ {join_bal(mid, hi)})"
    return join_bal(0, len(parts))


def _split_pre_core_suf(
    ct_ops: Sequence[str],
    opt_ops: Sequence[str],
    rsteps: Sequence[RewriteStep],
) -> Tuple[List[str], List[str], List[str], List[str], List[str], List[RewriteStep], List[RewriteStep]]:
    """Factor `ct_ops -> opt_ops` into `(pre_ct, pre_opt, core, suf_ct, suf_opt, pre_steps, suf_steps)`
    where `core` is untouched (`ct_ops = pre_ct + core + suf_ct`, `opt_ops = pre_opt + core + suf_opt`),
    so Lean NEVER unfolds the ~200-gate Gridsynth interior during Stage 2 proof checking!"""
    if not rsteps:
        return [], [], list(ct_ops), [], [], [], []
    # Find minimal prefix length `p_len` and suffix length `s_len` covering all boundary rewrites.
    # For Ross-Selinger normal forms, rewrites happen only within <=6 gates of start or end.
    # Check if splitting at prefix window `pw` and suffix window `sw` reproduces exact `opt_ops`.
    n = len(ct_ops)
    for pw in (0, 4, 8, 12, 16):
        for sw in (0, 4, 8, 12, 16):
            if pw + sw > n:
                continue
            pre_c = list(ct_ops[:pw])
            core = list(ct_ops[pw : n - sw])
            suf_c = list(ct_ops[n - sw :]) if sw > 0 else []
            pre_o, pre_st = compress_single_qubit_verified(pre_c, 0)
            suf_o, suf_st = compress_single_qubit_verified(suf_c, 0)
            if pre_o + core + suf_o == list(opt_ops):
                return pre_c, pre_o, core, suf_c, suf_o, pre_st, suf_st
    # Fallback: compress entire sequence as pre (only for short sequences)
    return list(ct_ops), list(opt_ops), [], [], [], list(rsteps), []


def _emit_small_compress_proof(ops_in: Sequence[str], steps: Sequence[RewriteStep]) -> str:
    """Emit exact `PCircuitEquiv M (mk1Q q inCodes) (mk1Q q outCodes)` for a tiny boundary block (len <= 16)."""
    if not steps:
        return "PCircuitEquiv.refl M _"

    rule_thm = {
        "T_T_S": ("p_t_t_eq_s M q", [2, 2], [1]),
        "S_S_Z": ("p_s_s_eq_z M q", [1, 1], [4]),
        "H_H_ID": ("p_h_self_inverse M q", [0, 0], []),
        "X_X_ID": ("p_x_self_inverse M q", [3, 3], []),
        "Z_Z_ID": ("p_z_self_inverse M q", [4, 4], []),
        "DIAG_T_S": ("p_diag_commute M (PGate.T q) (PGate.S q) rfl rfl", [2, 1], [1, 2]),
        "DIAG_T_Z": ("p_diag_commute M (PGate.T q) (PGate.Z q) rfl rfl", [2, 4], [4, 2]),
        "DIAG_S_Z": ("p_diag_commute M (PGate.S q) (PGate.Z q) rfl rfl", [1, 4], [4, 1]),
    }
    cur = [_OP_CODE[c] for c in ops_in]
    lines: List[str] = ["by"]
    for idx, st in enumerate(steps):
        thm, lhs_c, rhs_c = rule_thm[st.rule]
        pre = cur[: st.pos]
        post = cur[st.pos + 2 :]
        cur_next = pre + rhs_c + post
        pre_s = "[" + ", ".join(str(x) for x in pre) + "]"
        post_s = "[" + ", ".join(str(x) for x in post) + "]"
        cur_s = "[" + ", ".join(str(x) for x in cur) + "]"
        next_s = "[" + ", ".join(str(x) for x in cur_next) + "]"
        lhs_s = "[" + ", ".join(str(x) for x in lhs_c) + "]"
        rhs_s = "[" + ", ".join(str(x) for x in rhs_c) + "]"
        lines.append(f"  have hsplitL{idx} : {cur_s} = {pre_s} ++ {lhs_s} ++ {post_s} := rfl")
        lines.append(f"  have hsplitR{idx} : {next_s} = {pre_s} ++ {rhs_s} ++ {post_s} := rfl")
        lines.append(f"  have hstep{idx} : PCircuitEquiv M (mk1Q q {cur_s}) (mk1Q q {next_s}) := by")
        lines.append(f"    rw [hsplitL{idx}, hsplitR{idx}, mk1Q_append, mk1Q_append, mk1Q_append, mk1Q_append]")
        lines.append(f"    exact PCircuitEquiv.context (mk1Q q {pre_s}) (mk1Q q {post_s}) ({thm})")
        cur = cur_next
    chain = "hstep0"
    for idx in range(1, len(steps)):
        chain = f"PCircuitEquiv.trans ({chain}) hstep{idx}"
    lines.append(f"  exact {chain}")
    return "\n".join(lines)


def emit_and_verify_e2e_lean_cert(
    lean_root: Path,
    cert_name: str,
    n_qubits: int,
    live_edges: Sequence[Edge],
    eps_exp: int,
    budget_exp: int,
    templates_used: Dict[str, Tuple[SynthTemplate, List[str], List[str], List[RewriteStep]]],
    # Stage 1 layers: list of (kind, ideal_gates, tmpl_key, qubit)
    stage1_layers: Sequence[Tuple[str, List[PGate], Optional[str], Optional[int]]],
    routed_segments: Sequence[RoutedSegment],
    lean_bin: str = LEAN_BIN,
) -> Tuple[bool, float, List[str], str]:
    """Emit a real, self-contained Lean 4 end-to-end certificate importing
    `QuantumJIT.EndToEndApprox` and compile-verify it with Lean 4.20.0."""
    buckets = pack_live_edges(n_qubits, live_edges)
    bucket_str = ", ".join(hex(x) for x in buckets)

    angle_index_map = {
        "θ_ising": 0,
        "γ_qaoa": 1,
        "β_qaoa": 2,
        "qft_pi16": 3,
        "qft_pi32": 4,
        "qft_pi64": 5,
    }

    def fmt_pgate_oracle(g: PGate) -> str:
        if g.kind == "RZ":
            aidx = angle_index_map.get(g.angle_sym or "", 0)
            return f"PGate.RZ (q {g.q1}) (θ {aidx})"
        if g.q2 is None:
            return f"PGate.{g.kind} (q {g.q1})"
        return f"PGate.{g.kind} (q {g.q1}) (q {g.q2})"

    def fmt_pgates(gs: Sequence[PGate]) -> str:
        if not gs:
            return "[]"
        return "[" + ", ".join(fmt_pgate_oracle(g) for g in gs) + "]"

    lines: List[str] = []
    lines.append("import QuantumJIT.EndToEndApprox")
    lines.append("")
    lines.append(f"namespace QuantumJIT.{cert_name}")
    lines.append("open QuantumJIT")
    lines.append("open QuantumJIT.Approx")
    lines.append("open QuantumJIT.Approx.ErrBound")
    lines.append("open QuantumJIT.EndToEndApprox")
    lines.append("")
    lines.append(f"abbrev N : Nat := {n_qubits}")
    lines.append("abbrev q (k : Nat) : Fin N := Fin.ofNat' N k")
    lines.append("")
    lines.append(f"def livePacked : PackedAdj := [{bucket_str}]")
    lines.append("")
    # Inductive 1Q Clifford+T decoder + O(1) mapPCircuit & hardwareValidFast proofs (zero maxRecDepth!)
    lines.append("def mk1Q {Angle : Type} (q : Fin N) : List Nat → PCircuit Angle N")
    lines.append("  | [] => []")
    lines.append("  | 0 :: rest => PGate.H q :: mk1Q q rest")
    lines.append("  | 1 :: rest => PGate.S q :: mk1Q q rest")
    lines.append("  | 2 :: rest => PGate.T q :: mk1Q q rest")
    lines.append("  | 3 :: rest => PGate.X q :: mk1Q q rest")
    lines.append("  | _ :: rest => PGate.Z q :: mk1Q q rest")
    lines.append("")
    lines.append("theorem mk1Q_append {Angle : Type} (q : Fin N) (a b : List Nat) :")
    lines.append("    mk1Q (Angle := Angle) q (a ++ b) = mk1Q q a ++ mk1Q q b := by")
    lines.append("  induction a with")
    lines.append("  | nil => rfl")
    lines.append("  | cons x xs ih =>")
    lines.append("    match x with")
    lines.append("    | 0 | 1 | 2 | 3 | _ + 4 => simp only [List.cons_append, mk1Q, ih]")
    lines.append("")
    lines.append("theorem mapPCircuit_mk1Q {Angle : Type} (σ : QPerm N) (q : Fin N) (cs : List Nat) :")
    lines.append("    mapPCircuit (Angle := Angle) σ (mk1Q q cs) = mk1Q (σ.fwd q) cs := by")
    lines.append("  induction cs with")
    lines.append("  | nil => rfl")
    lines.append("  | cons x xs ih =>")
    lines.append("    match x with")
    lines.append("    | 0 | 1 | 2 | 3 | _ + 4 => simp only [mk1Q, mapPCircuit, mapPGate, ih]")
    lines.append("")
    lines.append("theorem hardwareValidFast_mk1Q {Angle : Type} (b : PackedAdj) (q : Fin N) (cs : List Nat) :")
    lines.append("    hardwareValidFast b (mk1Q (Angle := Angle) q cs) = true := by")
    lines.append("  induction cs with")
    lines.append("  | nil => rfl")
    lines.append("  | cons x xs ih =>")
    lines.append("    match x with")
    lines.append("    | 0 | 1 | 2 | 3 | _ + 4 => exact hardwareValidFast_cons_true rfl ih")
    lines.append("")

    # Emit each unique real pygridsynth Clifford+T template + Stage 2 exact compression theorem
    for tkey, (tmpl, ct_full, opt_full, rsteps) in templates_used.items():
        pre_c, pre_o, core, suf_c, suf_o, pre_st, suf_st = _split_pre_core_suf(ct_full, opt_full, rsteps)
        pre_c_codes = [_OP_CODE[c] for c in pre_c]
        pre_o_codes = [_OP_CODE[c] for c in pre_o]
        core_codes = [_OP_CODE[c] for c in core]
        suf_c_codes = [_OP_CODE[c] for c in suf_c]
        suf_o_codes = [_OP_CODE[c] for c in suf_o]
        lines.append(f"-- Real Ross-Selinger pygridsynth template `{tkey}` (theta={tmpl.theta:.6f}, eps=1e-{tmpl.eps_exp}, T={ct_full.count('T')}->{opt_full.count('T')})")
        lines.append(f"def preCT_{tkey} : List Nat := [{', '.join(str(x) for x in pre_c_codes)}]")
        lines.append(f"def preOpt_{tkey} : List Nat := [{', '.join(str(x) for x in pre_o_codes)}]")
        lines.append(f"def core_{tkey} : List Nat := {_fmt_nat_list_chunked(core_codes)}")
        lines.append(f"def sufCT_{tkey} : List Nat := [{', '.join(str(x) for x in suf_c_codes)}]")
        lines.append(f"def sufOpt_{tkey} : List Nat := [{', '.join(str(x) for x in suf_o_codes)}]")
        lines.append(f"def ct_{tkey} {{Angle : Type}} (q : Fin N) : PCircuit Angle N := mk1Q q (preCT_{tkey} ++ core_{tkey} ++ sufCT_{tkey})")
        lines.append(f"def opt_{tkey} {{Angle : Type}} (q : Fin N) : PCircuit Angle N := mk1Q q (preOpt_{tkey} ++ core_{tkey} ++ sufOpt_{tkey})")
        lines.append(f"theorem compressPre_{tkey} (M : PhaseModel) (q : Fin N) :")
        lines.append(f"    PCircuitEquiv M (mk1Q q preCT_{tkey}) (mk1Q q preOpt_{tkey}) := by")
        lines.append(f"  unfold preCT_{tkey} preOpt_{tkey}")
        p_str = _emit_small_compress_proof(pre_c, pre_st)
        if p_str.startswith("by\n"):
            for pl in p_str.splitlines()[1:]:
                lines.append(pl)
        else:
            lines.append("  exact " + p_str)
        lines.append(f"theorem compressSuf_{tkey} (M : PhaseModel) (q : Fin N) :")
        lines.append(f"    PCircuitEquiv M (mk1Q q sufCT_{tkey}) (mk1Q q sufOpt_{tkey}) := by")
        lines.append(f"  unfold sufCT_{tkey} sufOpt_{tkey}")
        s_str = _emit_small_compress_proof(suf_c, suf_st)
        if s_str.startswith("by\n"):
            for pl in s_str.splitlines()[1:]:
                lines.append(pl)
        else:
            lines.append("  exact " + s_str)
        lines.append(f"theorem compress_{tkey} (M : PhaseModel) (q : Fin N) :")
        lines.append(f"    PCircuitEquiv M (ct_{tkey} q) (opt_{tkey} q) := by")
        lines.append(f"  unfold ct_{tkey} opt_{tkey}")
        lines.append("  rw [mk1Q_append, mk1Q_append, mk1Q_append, mk1Q_append]")
        lines.append(f"  exact PCircuitEquiv.append (PCircuitEquiv.append (compressPre_{tkey} M q) (PCircuitEquiv.refl M _)) (compressSuf_{tkey} M q)")
        lines.append(f"theorem map_opt_{tkey} {{Angle : Type}} (σ : QPerm N) (q : Fin N) :")
        lines.append(f"    mapPCircuit (Angle := Angle) σ (opt_{tkey} q) = opt_{tkey} (σ.fwd q) :=")
        lines.append(f"  mapPCircuit_mk1Q σ q (preOpt_{tkey} ++ core_{tkey} ++ sufOpt_{tkey})")
        lines.append(f"theorem valid_opt_{tkey} {{Angle : Type}} (b : PackedAdj) (q : Fin N) :")
        lines.append(f"    hardwareValidFast b (opt_{tkey} (Angle := Angle) q) = true :=")
        lines.append(f"  hardwareValidFast_mk1Q b q (preOpt_{tkey} ++ core_{tkey} ++ sufOpt_{tkey})")
        lines.append("")

    # Build Stage 1 idealLayers, ctLayers, εs, and per-layer Stage 2 opt chunks
    num_synth_layers = sum(1 for k, _, _, _ in stage1_layers if k == "SYNTH_RZ")
    ideal_entries: List[str] = []
    ct_entries: List[str] = []
    opt_entries: List[str] = []
    eps_entries: List[str] = []
    synth_hyp_decls: List[str] = []
    synth_idx = 0

    for lidx, (lkind, igates, tkey, lq) in enumerate(stage1_layers):
        if lkind == "SYNTH_RZ":
            assert tkey is not None and lq is not None
            ideal_s = fmt_pgates(igates)
            ideal_entries.append(ideal_s)
            ct_entries.append(f"ct_{tkey} (q {lq})")
            opt_entries.append(f"opt_{tkey} (q {lq})")
            eps_entries.append(f"ErrBound.invPow10 {eps_exp}")
            synth_hyp_decls.append(
                f"    (hSynth{synth_idx} : SM.metric.distLe (evalPCircuit M (ct_{tkey} (q {lq}))) "
                f"(evalPCircuit M {ideal_s}) (ErrBound.invPow10 {eps_exp}))"
            )
            synth_idx += 1
        else:
            s = fmt_pgates(igates)
            ideal_entries.append(s)
            ct_entries.append(s)
            opt_entries.append(s)
            eps_entries.append("ErrBound.zero")

    lines.append("def idealLayers (M : PhaseModel) (θ : Nat → M.Angle) :")
    lines.append("    List (PCircuit M.Angle N) :=")
    lines.append("  [\n    " + ",\n    ".join(ideal_entries) + "\n  ]")
    lines.append("")
    lines.append("def ctLayers (M : PhaseModel) : List (PCircuit M.Angle N) :=")
    lines.append("  [\n    " + ",\n    ".join(ct_entries) + "\n  ]")
    lines.append("")
    lines.append("def optLayers (M : PhaseModel) : List (PCircuit M.Angle N) :=")
    lines.append("  [\n    " + ",\n    ".join(opt_entries) + "\n  ]")
    lines.append("")
    lines.append("def εs : List ErrBound :=")
    lines.append("  [" + ", ".join(eps_entries) + "]")
    lines.append("")
    lines.append(f"theorem sumList_le_scale : ErrBound.sumList εs ≤ₑ ErrBound.scale {num_synth_layers} (ErrBound.invPow10 {eps_exp}) := by")
    lines.append("  unfold εs")
    lines.append("  have hbase := ErrBound.scale_eq_sum_replicate " + str(num_synth_layers) + f" (ErrBound.invPow10 {eps_exp})")
    lines.append("  have hstrip : ErrBound.sumList [" + ", ".join(eps_entries) + "] ≤ₑ ErrBound.sumList (List.replicate " + str(num_synth_layers) + f" (ErrBound.invPow10 {eps_exp})) := by")
    peel_term = "ErrBound.le_refl ErrBound.zero"
    for e_str in reversed(eps_entries):
        if e_str == "ErrBound.zero":
            peel_term = f"ErrBound.le_trans (ErrBound.zero_add_le _) ({peel_term})"
        else:
            peel_term = f"ErrBound.add_le_add (ErrBound.le_refl _) ({peel_term})"
    lines.append(f"    exact {peel_term}")
    lines.append("  exact ErrBound.le_trans hstrip hbase")
    lines.append("")
    lines.append(f"theorem budget_ok : ErrBound.sumList εs ≤ₑ ErrBound.invPow10 {budget_exp} :=")
    lines.append(f"  ErrBound.le_trans sumList_le_scale (by decide : ErrBound.scale {num_synth_layers} (ErrBound.invPow10 {eps_exp}) ≤ₑ ErrBound.invPow10 {budget_exp})")
    lines.append("")

    # Stage 2 proof: `ctLayers.flatten ≡ optLayers.flatten`
    lines.append("theorem stage2_exact (M : PhaseModel) :")
    lines.append("    PCircuitEquiv M (ctLayers M).flatten (optLayers M).flatten := by")
    lines.append("  unfold ctLayers optLayers")
    lines.append("  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]")
    for lidx, (lkind, _, tkey, lq) in enumerate(stage1_layers):
        if lidx + 1 < len(stage1_layers):
            if lkind == "SYNTH_RZ":
                lines.append(f"  refine PCircuitEquiv.append (compress_{tkey} M (q {lq})) ?_")
            else:
                lines.append("  refine PCircuitEquiv.append (PCircuitEquiv.refl M _) ?_")
        else:
            if lkind == "SYNTH_RZ":
                lines.append(f"  exact compress_{tkey} M (q {lq})")
            else:
                lines.append("  exact PCircuitEquiv.refl M _")
    lines.append("")

    # Stage 3 routed segments: emit leaf defs & balanced-tree `PCircuitEquivPerm` + `hardwareValidFast`!
    all_swaps_flat: List[Tuple[int, int]] = []
    seg_sw_prefix: List[List[Tuple[int, int]]] = []
    for seg in routed_segments:
        seg_sw_prefix.append(list(all_swaps_flat))
        all_swaps_flat.extend(seg.swaps_added)

    def fmt_swaps(sws: Sequence[Tuple[int, int]]) -> str:
        if not sws:
            return "[]"
        return "[" + ", ".join(f"(q {a}, q {b})" for a, b in sws) + "]"

    for sidx, seg in enumerate(routed_segments):
        sw_pre = seg_sw_prefix[sidx]
        lines.append(f"def swPre{sidx} : List (Fin N × Fin N) := {fmt_swaps(sw_pre)}")
        lines.append(f"def swAdd{sidx} : List (Fin N × Fin N) := {fmt_swaps(seg.swaps_added)}")
        if seg.kind == "MAPPED_SYNTH":
            assert seg.template_key is not None and seg.logical_qubit is not None and seg.phys_qubit is not None
            lines.append(f"def segLog{sidx} (M : PhaseModel) : PCircuit M.Angle N := opt_{seg.template_key} (q {seg.logical_qubit})")
            lines.append(f"def segOut{sidx} (M : PhaseModel) : PCircuit M.Angle N := opt_{seg.template_key} (q {seg.phys_qubit})")
            lines.append(f"theorem segPerm{sidx} (M : PhaseModel) :")
            lines.append(f"    PCircuitEquivPerm M (mapPCircuit (QPerm.ofSwaps swPre{sidx}) (segLog{sidx} M)) (segOut{sidx} M) (QPerm.ofSwaps swAdd{sidx}) := by")
            lines.append(f"  unfold segLog{sidx} segOut{sidx} swAdd{sidx}")
            lines.append(f"  have hq : (QPerm.ofSwaps swPre{sidx}).fwd (q {seg.logical_qubit}) = q {seg.phys_qubit} := by decide")
            lines.append(f"  rw [map_opt_{seg.template_key}, hq]")
            lines.append("  exact perm_ext (perm_refl M _) (fun _ => rfl)")
            lines.append(f"theorem segValid{sidx} (M : PhaseModel) : hardwareValidFast livePacked (segOut{sidx} M) = true :=")
            lines.append(f"  valid_opt_{seg.template_key} livePacked (q {seg.phys_qubit})")
        elif seg.kind == "MAPPED_EXACT":
            lines.append(f"def segLog{sidx} (M : PhaseModel) : PCircuit M.Angle N := {fmt_pgates(seg.logical_gates)}")
            lines.append(f"def segOut{sidx} (M : PhaseModel) : PCircuit M.Angle N := {fmt_pgates(seg.routed_gates)}")
            touched: Dict[int, int] = {}
            for lg, pg in zip(seg.logical_gates, seg.routed_gates):
                touched[lg.q1] = pg.q1
                if lg.q2 is not None and pg.q2 is not None:
                    touched[lg.q2] = pg.q2
            lines.append(f"theorem segPerm{sidx} (M : PhaseModel) :")
            lines.append(f"    PCircuitEquivPerm M (mapPCircuit (QPerm.ofSwaps swPre{sidx}) (segLog{sidx} M)) (segOut{sidx} M) (QPerm.ofSwaps swAdd{sidx}) := by")
            lines.append(f"  unfold segLog{sidx} segOut{sidx} swAdd{sidx}")
            q_hyps = []
            for lq_i, pq_i in sorted(touched.items()):
                lines.append(f"  have hq_{lq_i} : (QPerm.ofSwaps swPre{sidx}).fwd (q {lq_i}) = q {pq_i} := by decide")
                q_hyps.append(f"hq_{lq_i}")
            rw_list = ", ".join(["mapPCircuit", "mapPGate"] + q_hyps)
            lines.append(f"  simp only [{rw_list}]")
            lines.append("  exact perm_ext (perm_refl M _) (fun _ => rfl)")
            lines.append(f"theorem segValid{sidx} (M : PhaseModel) : hardwareValidFast livePacked (segOut{sidx} M) = true := by")
            lines.append(f"  unfold segOut{sidx}")
            vterm = "rfl"
            for pg in reversed(seg.routed_gates):
                if pg.q2 is None:
                    vterm = f"hardwareValidFast_cons_true rfl ({vterm})"
                else:
                    vterm = f"hardwareValidFast_cons_true (show PackedAdj.hasEdge livePacked {pg.q1} {pg.q2} = true by decide) ({vterm})"
            lines.append(f"  exact {vterm}")
        elif seg.kind == "ONEWAY_CX":
            assert seg.path is not None and len(seg.logical_gates) == 1
            lg = seg.logical_gates[0]
            assert lg.q2 is not None
            pu, pv = seg.path[0], seg.path[-1]
            mids = seg.path[1:-1]
            mids_s = "[" + ", ".join(f"q {m}" for m in mids) + "]"
            lines.append(f"def segLog{sidx} (M : PhaseModel) : PCircuit M.Angle N := [PGate.CX (q {lg.q1}) (q {lg.q2})]")
            lines.append(f"def segOut{sidx} (M : PhaseModel) : PCircuit M.Angle N := onewayCX (q {pu}) {mids_s} (q {pv})")
            lines.append(f"theorem segPerm{sidx} (M : PhaseModel) :")
            lines.append(f"    PCircuitEquivPerm M (mapPCircuit (QPerm.ofSwaps swPre{sidx}) (segLog{sidx} M)) (segOut{sidx} M) (QPerm.ofSwaps swAdd{sidx}) := by")
            lines.append(f"  unfold segLog{sidx} segOut{sidx} swAdd{sidx}")
            lines.append(f"  have hq1 : (QPerm.ofSwaps swPre{sidx}).fwd (q {lg.q1}) = q {pu} := by decide")
            lines.append(f"  have hq2 : (QPerm.ofSwaps swPre{sidx}).fwd (q {lg.q2}) = q {pv} := by decide")
            lines.append("  simp only [mapPCircuit, mapPGate, hq1, hq2]")
            lines.append(f"  exact perm_oneway_cx_route M (q {pu}) {mids_s} (q {pv}) (by decide)")
            lines.append(f"theorem segValid{sidx} (M : PhaseModel) : hardwareValidFast livePacked (segOut{sidx} M) = true :=")
            lines.append(f"  hardwareValidFast_onewayCX livePacked (q {pu}) {mids_s} (q {pv}) (by decide) (by decide)")
        lines.append("")

    def build_tree(lo: int, hi: int) -> Tuple[str, str, str, str, str]:
        if hi - lo == 1:
            return (
                f"(segLog{lo} M)",
                f"(segOut{lo} M)",
                f"swAdd{lo}",
                f"(segPerm{lo} M)",
                f"(segValid{lo} M)",
            )
        mid = (lo + hi) // 2
        l_log, l_out, l_sw, l_perm, l_val = build_tree(lo, mid)
        r_log, r_out, r_sw, r_perm, r_val = build_tree(mid, hi)
        return (
            f"({l_log} ++ {r_log})",
            f"({l_out} ++ {r_out})",
            f"({l_sw} ++ {r_sw})",
            f"(perm_combine_subtrees {l_perm} {r_perm})",
            f"(hardwareValidFast_append_true {l_val} {r_val})",
        )

    t_log, t_out, t_sw, t_perm, t_val = build_tree(0, len(routed_segments))
    lines.append(f"def routedCircuit (M : PhaseModel) : PCircuit M.Angle N := {t_out}")
    lines.append(f"def finalPerm : QPerm N := QPerm.ofSwaps {t_sw}")
    lines.append("")
    lines.append("theorem stage3_opt_eq_tree (M : PhaseModel) :")
    lines.append(f"    (optLayers M).flatten = {t_log} := by")
    lines.append("  simp only [optLayers, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,")
    seg_log_names = ", ".join(f"segLog{i}" for i in range(len(routed_segments)))
    lines.append(f"             {seg_log_names}]")
    lines.append("")
    lines.append("theorem stage3_perm (M : PhaseModel) :")
    lines.append("    PCircuitEquivPerm M (optLayers M).flatten (routedCircuit M) finalPerm := by")
    lines.append("  rw [stage3_opt_eq_tree M]")
    lines.append("  exact perm_root_of_subtrees " + t_perm)
    lines.append("")
    lines.append("theorem hardware_valid (M : PhaseModel) :")
    lines.append("    hardwareValidFast livePacked (routedCircuit M) = true :=")
    lines.append(f"  {t_val}")
    lines.append("")

    # Master end-to-end certificate theorem invoking `e2e_approx_permuted_sound`!
    lines.append("theorem e2e_verified_cert")
    lines.append("    (M : PhaseModel) (SM : StateUnitaryMetric M N) (θ : Nat → M.Angle)")
    for hdecl in synth_hyp_decls:
        lines.append(hdecl)
    lines.append("    :")
    lines.append("    SM.metric.distLe")
    lines.append("      (evalPCircuit M (routedCircuit M))")
    lines.append("      (SM.metric.comp (permuteState finalPerm)")
    lines.append("        (evalPCircuit M (idealLayers M θ).flatten))")
    lines.append(f"      (ErrBound.invPow10 {budget_exp})")
    lines.append("    ∧ hardwareValidFast livePacked (routedCircuit M) = true := by")
    lines.append("  have hStage1 : PairwiseApprox SM.metric")
    lines.append("      ((ctLayers M).map (evalPCircuit M))")
    lines.append("      ((idealLayers M θ).map (evalPCircuit M))")
    lines.append("      εs := by")
    lines.append("    unfold ctLayers idealLayers εs")
    pw_term = "PairwiseApprox.nil"
    s_rev = synth_idx - 1
    for lkind, _, _, _ in reversed(stage1_layers):
        if lkind == "SYNTH_RZ":
            pw_term = f"(pairwise_cons_approx SM hSynth{s_rev} {pw_term})"
            s_rev -= 1
        else:
            pw_term = f"(pairwise_cons_exact SM _ {pw_term})"
    lines.append(f"    exact {pw_term}")
    lines.append("  let pipe : ApproxPermPipeline M SM := {")
    lines.append("    idealLayers := idealLayers M θ")
    lines.append("    ctLayers    := ctLayers M")
    lines.append("    c_opt       := (optLayers M).flatten")
    lines.append("    c_routed    := routedCircuit M")
    lines.append("    σ           := finalPerm")
    lines.append("    livePacked  := livePacked")
    lines.append("    εs          := εs")
    lines.append(f"    ε_budget    := ErrBound.invPow10 {budget_exp}")
    lines.append("    hStage1     := hStage1")
    lines.append("    hBudget     := budget_ok")
    lines.append("    hStage2     := stage2_exact M")
    lines.append("    hStage3     := stage3_perm M")
    lines.append("    hHardware   := hardware_valid M")
    lines.append("  }")
    lines.append("  exact e2e_approx_permuted_sound pipe")
    lines.append("")
    lines.append("#print axioms e2e_verified_cert")
    lines.append(f"end QuantumJIT.{cert_name}")
    lines.append("")

    cert_dir = lean_root / "QuantumJIT" / "GeneratedE2E"
    cert_dir.mkdir(parents=True, exist_ok=True)
    cert_path = cert_dir / f"{cert_name}.lean"
    cert_path.write_text("\n".join(lines))

    env = os.environ.copy()
    env["LEAN_PATH"] = str(lean_root / ".lake" / "build" / "lib" / "lean")
    t0 = time.perf_counter()
    proc = subprocess.run(
        [lean_bin, str(cert_path)],
        cwd=str(lean_root),
        env=env,
        capture_output=True,
        text=True,
        timeout=180,
    )
    elapsed_s = time.perf_counter() - t0
    ok = proc.returncode == 0
    axioms: List[str] = []
    for ln in proc.stdout.splitlines():
        if "depends on axioms:" in ln:
            axioms.append(ln.strip())
    msg = (proc.stdout + "\n" + proc.stderr).strip()
    return ok, elapsed_s, axioms, msg


# ---------------------------------------------------------------------------
# Full Pillar C Benchmark Runner
# ---------------------------------------------------------------------------

def run_pillar_c(lean_root: Path, lean_bin: str) -> Dict[str, object]:
    print("=== PILLAR C: End-to-End Gridsynth -> Clifford+T -> Permuted Silicon Pipeline ===")
    backends = {
        "sherbrooke": load_backend_model("sherbrooke"),
        "torino": load_backend_model("torino"),
    }

    # Part 1: Single-angle Ross-Selinger Gridsynth precision sweep table
    angle_specs = [
        ("Ising_theta_0.137", 0.137),
        ("QAOA_gamma_0.42", 0.42),
        ("QAOA_beta_0.27", 0.27),
        ("QFT_pi_over_16", math.pi / 16.0),
        ("QFT_pi_over_32", math.pi / 32.0),
        ("QFT_pi_over_64", math.pi / 64.0),
    ]
    gridsynth_sweep: List[Dict[str, object]] = []
    for name, theta in angle_specs:
        for eps_exp in (5, 7, 9):
            tmpl = synthesize_rz_gridsynth(name, theta, eps_exp)
            opt_ops, rsteps = compress_single_qubit_verified(tmpl.clifford_t_ops, 0)
            eq_diff = verify_1q_equivalence(tmpl.clifford_t_ops, opt_ops)
            assert eq_diff < 1e-12
            gridsynth_sweep.append(
                {
                    "angle_name": name,
                    "theta_rad": round(theta, 8),
                    "eps_target": f"1e-{eps_exp}",
                    "eps_exp": eps_exp,
                    "raw_gates": tmpl.total_gates,
                    "t_count_raw": tmpl.t_count,
                    "t_count_after_1q_compress": opt_ops.count("T"),
                    "spectral_norm_exact": tmpl.spectral_norm_exact,
                    "spectral_norm_proj": tmpl.spectral_norm_proj,
                    "verified_le_eps": tmpl.spectral_norm_exact <= 10.0 ** (-eps_exp),
                    "synth_time_ms": round(tmpl.synth_time_ms, 2),
                }
            )
            print(
                f"  [Gridsynth] {name:18s} eps=1e-{eps_exp} | T={tmpl.t_count:3d} "
                f"gates={tmpl.total_gates:3d} | ||U-Rz||_2={tmpl.spectral_norm_exact:.3e} "
                f"({tmpl.synth_time_ms:.1f} ms)"
            )

    # Part 2: End-to-End 50q & 127q Pipelines on FakeSherbrooke (127q) & FakeTorino (133q) with 3 dead couplers
    scenarios = [
        ("sherbrooke", 50, "ising_trotter", 7, 5),
        ("sherbrooke", 127, "ising_trotter", 7, 5),
        ("sherbrooke", 127, "ising_trotter", 9, 7),
        ("sherbrooke", 127, "qaoa_042", 7, 5),
        ("sherbrooke", 127, "qft_small_angles", 7, 5),
        ("torino", 50, "qft_small_angles", 7, 5),
        ("torino", 127, "ising_trotter", 7, 5),
        ("torino", 127, "qaoa_042", 5, 3),
        ("torino", 127, "qft_small_angles", 9, 7),
    ]

    e2e_runs: List[Dict[str, object]] = []
    for idx, (bname, n_active, bkind, eps_exp, budget_exp) in enumerate(scenarios):
        model = backends[bname]
        active_nodes = connected_bfs_nodes(model.num_qubits, model.undir_edges, n_active, start=0)
        dead_edges, live_edges = pick_3_dead_couplers(model, active_nodes)
        live_errors = {e: model.edge_errors[e] for e in live_edges}

        layers = build_benchmark_layers(bkind, n_active, model, active_nodes, dead_edges, live_edges)

        # Stage 1: Synthesize all continuous RZ layers via pygridsynth
        t_synth0 = time.perf_counter()
        templates_used: Dict[str, Tuple[SynthTemplate, List[str], List[str], List[RewriteStep]]] = {}
        stage1_layers: List[Tuple[str, List[PGate], Optional[str], Optional[int]]] = []
        stage2_segments: List[Tuple[str, List[PGate], Optional[str], Optional[int]]] = []

        t_before = 0
        t_after = 0
        total_ct_before = 0
        total_ct_after = 0
        num_synth = 0
        max_gate_err = 0.0
        sum_numeric_err = 0.0
        stage2_rewrites = 0

        for lay in layers:
            if lay.kind == "SYNTH_RZ":
                assert lay.theta_label is not None and lay.theta_val is not None and lay.qubit is not None
                tmpl = synthesize_rz_gridsynth(lay.theta_label, lay.theta_val, eps_exp)
                tkey = f"{lay.theta_label}_e{eps_exp}_{''.join(lay.prefix_1q)}_{''.join(lay.suffix_1q)}"
                if tkey not in templates_used:
                    ct_full = list(lay.prefix_1q) + list(tmpl.clifford_t_ops) + list(lay.suffix_1q)
                    opt_full, rsteps = compress_single_qubit_verified(ct_full, 0)
                    eq_diff = verify_1q_equivalence(ct_full, opt_full)
                    assert eq_diff < 1e-12, f"Stage 2 rewrite mismatch: {eq_diff}"
                    templates_used[tkey] = (tmpl, ct_full, opt_full, rsteps)
                _, ct_full, opt_full, rsteps = templates_used[tkey]

                t_before += ct_full.count("T")
                t_after += opt_full.count("T")
                total_ct_before += len(ct_full)
                total_ct_after += len(opt_full)
                stage2_rewrites += len(rsteps)
                num_synth += 1
                max_gate_err = max(max_gate_err, tmpl.spectral_norm_exact)
                sum_numeric_err += tmpl.spectral_norm_exact

                stage1_layers.append(("SYNTH_RZ", lay.ideal_gates, tkey, lay.qubit))
                stage2_segments.append(
                    ("SYNTH_OPT", [PGate(c, lay.qubit) for c in opt_full], tkey, lay.qubit)
                )
            else:
                stage1_layers.append(("EXACT_CLIFFORD", lay.ideal_gates, None, None))
                stage2_segments.append(("EXACT", lay.ideal_gates, None, None))
        synth_wall_ms = (time.perf_counter() - t_synth0) * 1000.0

        # Stage 3: Route around 3 dead couplers via verified PCircuitEquivPerm
        t_route0 = time.perf_counter()
        routed_segs, all_swaps, final_fwd = route_segments_permuted(
            model.num_qubits, live_errors, stage2_segments
        )
        route_wall_ms = (time.perf_counter() - t_route0) * 1000.0

        # Audit 2Q gate count & dead coupler touches
        orig_2q = sum(1 for lay in layers for g in lay.ideal_gates if g.is_two_qubit())
        routed_2q = sum(1 for seg in routed_segs for g in seg.routed_gates if g.is_two_qubit())
        dead_touches = sum(
            1
            for seg in routed_segs
            for g in seg.routed_gates
            if g.is_two_qubit() and g.q2 is not None and canon_edge(g.q1, g.q2) not in live_edges
        )
        assert dead_touches == 0, f"Dead coupler touched in routed circuit: {dead_touches}"

        # Emit & compile-verify real Lean 4 EndToEndApprox certificate!
        cert_name = f"E2ECert_{idx}_{bname}_{n_active}q_{bkind}_e{eps_exp}"
        lean_ok, lean_s, lean_axioms, lean_msg = emit_and_verify_e2e_lean_cert(
            lean_root=lean_root,
            cert_name=cert_name,
            n_qubits=model.num_qubits,
            live_edges=sorted(live_edges),
            eps_exp=eps_exp,
            budget_exp=budget_exp,
            templates_used=templates_used,
            stage1_layers=stage1_layers,
            routed_segments=routed_segs,
            lean_bin=lean_bin,
        )
        if not lean_ok:
            print(f"  [ERROR] Lean cert {cert_name} failed:\n{lean_msg[:1200]}")
            raise RuntimeError(f"Lean cert {cert_name} failed!")

        certified_budget_rational = f"{num_synth} / 10^{eps_exp}"
        certified_budget_float = num_synth * (10.0 ** (-eps_exp))
        target_budget_float = 10.0 ** (-budget_exp)
        assert certified_budget_float <= target_budget_float

        rec = {
            "scenario_id": cert_name,
            "backend": model.name,
            "backend_qubits": model.num_qubits,
            "active_qubits": n_active,
            "benchmark": bkind,
            "dead_couplers": [list(e) for e in dead_edges],
            "eps_per_gate": f"1e-{eps_exp}",
            "eps_budget_target": f"1e-{budget_exp}",
            "num_synthesized_rz": num_synth,
            "certified_cum_budget_rational": certified_budget_rational,
            "certified_cum_budget_float": certified_budget_float,
            "actual_numeric_sum_spectral_norm": sum_numeric_err,
            "max_single_gate_spectral_norm": max_gate_err,
            "t_count_before_stage2": t_before,
            "t_count_after_stage2": t_after,
            "t_count_saved": t_before - t_after,
            "ct_gates_before_stage2": total_ct_before,
            "ct_gates_after_stage2": total_ct_after,
            "stage2_verified_rewrites": stage2_rewrites,
            "orig_2q_gates": orig_2q,
            "routed_2q_gates": routed_2q,
            "swaps_inserted": len(all_swaps),
            "dead_coupler_touches": dead_touches,
            "synth_time_ms": round(synth_wall_ms, 2),
            "route_time_ms": round(route_wall_ms, 2),
            "lean_verified": lean_ok,
            "lean_verify_s": round(lean_s, 3),
            "lean_axioms": lean_axioms,
        }
        e2e_runs.append(rec)
        print(
            f"  [E2E PASS] {model.name:15s} {n_active:3d}q {bkind:16s} eps=1e-{eps_exp} | "
            f"RZ={num_synth:2d} | T:{t_before:4d}->{t_after:4d} (-{t_before-t_after:2d}) | "
            f"2Q:{orig_2q:2d}->{routed_2q:3d} (swaps={len(all_swaps):2d}, dead=0) | "
            f"cum_err={certified_budget_float:.2e}<=1e-{budget_exp} | Lean={lean_s:.2f}s"
        )

    return {
        "gridsynth_precision_sweep": gridsynth_sweep,
        "e2e_pipeline_runs": e2e_runs,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean-root", type=Path, default=LEAN_ROOT)
    parser.add_argument("--lean-bin", type=str, default=LEAN_BIN)
    parser.add_argument("--out", type=Path, default=Path(RESULTS_DIR / "archive" / "e2e_gridsynth_raw.json"))
    args = parser.parse_args()

    res = run_pillar_c(args.lean_root, args.lean_bin)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(res, indent=2))
    print(f"Saved Pillar C results to {args.out}")


if __name__ == "__main__":
    main()
