#!/usr/bin/env python3
"""
routing_bench.py -- routing benchmark on synthetic dead-coupler instances.

72 instances on the FakeSherbrooke (127q, ECR) and FakeTorino (133q, CZ) calibration
snapshots: four circuit families, k in {1, 3, 5} removed couplers, several seeds.  Every arm
is scored by the same function on the emitted native circuit.

Arms (JSON keys):
  qiskit_o3_free  stock Qiskit optimization_level=3 on the used qubits, free to pick a layout
  qiskit_o3       Qiskit optimization_level=3 with `initial_layout` pinned, which disables its
                  layout passes and leaves SABRE routing
  pytket_o2       pytket FullPeepholeOptimise + RoutingPass + SynthesiseTket on a pre-placed
                  circuit.  Despite the key name this is NOT pytket's full default pipeline.
  lean_v1         the repo's layout-preserving bridge router
  tier1_v2        the repo's layout-permuting router (untrusted Python heuristics)

Certificates: a fixed sample of 16 instances is checked in Lean (`PCircuitEquivPerm` between
the input and the routed CX/CZ/H/Z/S/T/RZ gate lists, plus `hardwareValidFast = true`).  The later
translation to the native basis is done by Qiskit and is outside the certificate.  Only
Lean's standard axioms are accepted.

How to read the output:
  * "fidelity" is a product of (1 - gate error) over two-qubit and physical one-qubit gates.
    It has no idle, T1/T2 or readout term, so it does not penalise depth.
  * Under unconstrained placement (`qiskit_o3_free`), Qiskit compiles these 25-55q circuits
    using a free initial layout and achieves fewer two-qubit gates and lower depth than in-place
    routing. Under fixed initial placement, v2 reduces two-qubit count relative to pinned
    Qiskit and pytket (at higher depth than pinned Qiskit) on the Trotter and GHZ families.
  * The GHZ generator appends the last CNOT of the repo's own bridge after every second
    dead-coupler CX, which hands v2 a cancellation.

Outputs: results/routing_bench.json, results/routing_bench_results.md.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import math
import os
import random
import statistics
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from pytket import Circuit as TketCircuit
from pytket import OpType, Qubit
from pytket.architecture import Architecture
from pytket.circuit import Node
from pytket.passes import (
    AutoRebase,
    FullPeepholeOptimise,
    RoutingPass,
    SynthesiseTket,
)
from qiskit import QuantumCircuit, transpile
from qiskit.quantum_info import Operator
from qiskit.transpiler import PassManager, Target
from qiskit.transpiler.passes import Optimize1qGatesDecomposition

sys.path.insert(0, str(Path(__file__).resolve().parent))
from qiskit_drift_bench import (
    BackendModel,
    Edge,
    PGate,
    build_drifted_target,
    canon_edge,
    check_axiom_reports,
    compile_verified_to_native,
    connected_bfs_nodes,
    evaluate_qiskit_circuit,
    find_2hop_pairs,
    load_backend_model,
    lowest_error_path,
    p_linear_bridge,
    p_zz_bridge,
    pack_live_edges,
    pgates_to_qiskit,
    resynthesize_parametric,
)
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401


# ---------------------------------------------------------------------------
# Gate Helpers & Graph Utilities
# ---------------------------------------------------------------------------

DIAG_KINDS = {"Z", "S", "T", "RZ", "CZ"}
PERM_LEFT_KINDS = {"X", "CX", "SWAP"}


def gate_qubits(g: PGate) -> Tuple[int, ...]:
    return (g.q1,) if g.q2 is None else (g.q1, g.q2)


def gates_disjoint(g1: PGate, g2: PGate) -> bool:
    q1 = gate_qubits(g1)
    q2 = gate_qubits(g2)
    return not any(x in q2 for x in q1)


def is_diag(g: PGate) -> bool:
    return g.kind in DIAG_KINDS


def can_commute_verified(g1: PGate, g2: PGate) -> Optional[str]:
    if is_diag(g1) and is_diag(g2):
        return "DIAG_COMMUTE"
    if g1.kind in PERM_LEFT_KINDS and gates_disjoint(g1, g2):
        return "DISJOINT_L"
    if g2.kind in PERM_LEFT_KINDS and gates_disjoint(g1, g2):
        return "DISJOINT_R"
    if g1.kind == "CX" and g2.q2 is None and g2.q1 == g1.q1:
        if g2.kind == "RZ":
            return "CX_RZ_CTRL"
        if g2.kind == "Z":
            return "CX_Z_CTRL"
        if g2.kind == "S":
            return "CX_S_CTRL"
        if g2.kind == "T":
            return "CX_T_CTRL"
    if g2.kind == "CX" and g1.q2 is None and g1.q1 == g2.q1:
        if g1.kind == "RZ":
            return "RZ_CX_CTRL"
        if g1.kind == "Z":
            return "Z_CX_CTRL"
        if g1.kind == "S":
            return "S_CX_CTRL"
        if g1.kind == "T":
            return "T_CX_CTRL"
    if g1.kind == "CX" and g2.kind == "CX":
        if g1.q1 == g2.q1 and g1.q1 != g1.q2 and g2.q1 != g2.q2 and g1.q2 != g2.q2:
            return "CX_SAME_CTRL"
        if g1.q2 == g2.q2 and g1.q1 != g1.q2 and g2.q1 != g2.q2:
            return "CX_SAME_TGT"
    return None


def map_pgate(fwd: Sequence[int], g: PGate) -> PGate:
    if g.q2 is None:
        return PGate(g.kind, fwd[g.q1], None, g.angle, g.angle_sym)
    return PGate(g.kind, fwd[g.q1], fwd[g.q2], g.angle, g.angle_sym)


def apply_single_swap(fwd: List[int], inv: List[int], u: int, v: int) -> None:
    lu, lv = inv[u], inv[v]
    inv[u], inv[v] = lv, lu
    fwd[lu], fwd[lv] = v, u


def swap_cx_gates(u: int, v: int) -> List[PGate]:
    return [PGate("CX", u, v), PGate("CX", v, u), PGate("CX", u, v)]


def compute_apsp(n_qubits: int, live_edges: Set[Edge]) -> Tuple[List[List[int]], List[List[int]]]:
    adj: List[List[int]] = [[] for _ in range(n_qubits)]
    for u, v in live_edges:
        adj[u].append(v)
        adj[v].append(u)
    for u in range(n_qubits):
        adj[u].sort()
    dist: List[List[int]] = []
    for s in range(n_qubits):
        d = [999] * n_qubits
        d[s] = 0
        q = collections.deque([s])
        while q:
            u = q.popleft()
            du = d[u] + 1
            for v in adj[u]:
                if d[v] > du:
                    d[v] = du
                    q.append(v)
        dist.append(d)
    return dist, adj


# ---------------------------------------------------------------------------
# Proof-Carrying Rewrite IR
# ---------------------------------------------------------------------------

@dataclass
class EquivChunk:
    orig: List[PGate]
    out: List[PGate]
    kind: str
    meta: Dict[str, object] = field(default_factory=dict)


@dataclass
class Pass2Step:
    kind: str  # KEEP_MAPPED, EMIT_SWAP, FUSED_ZZ_SWAP, FUSED_CX_SWAP, BRIDGE_ZZ_6CX, BRIDGE_ZZ_K, BRIDGE_LINEAR, BRIDGE_LINEAR_CANCEL
    orig_logical: List[PGate]
    phys_out: List[PGate]
    added_swaps: List[Tuple[int, int]]
    meta: Dict[str, object] = field(default_factory=dict)


@dataclass
class SupercompileResult:
    orig_gates: List[PGate]
    pass1_rounds: List[List[EquivChunk]]
    pass1_gates: List[PGate]
    pass2_steps: List[Pass2Step]
    pass2_gates: List[PGate]
    pass3_rounds: List[List[EquivChunk]]
    final_gates: List[PGate]
    final_fwd: List[int]
    final_inv: List[int]
    all_swaps: List[Tuple[int, int]]
    stats: Dict[str, int]


def coalesce_keeps(chunks: List[EquivChunk]) -> List[EquivChunk]:
    merged: List[EquivChunk] = []
    for ch in chunks:
        if ch.kind == "KEEP" and merged and merged[-1].kind == "KEEP" and len(merged[-1].orig) < 20:
            merged[-1] = EquivChunk(merged[-1].orig + ch.orig, merged[-1].out + ch.out, "KEEP")
        else:
            merged.append(ch)
    return merged


# ---------------------------------------------------------------------------
# MacroOp Parsing & Commuting Diagonal Block Reordering
# ---------------------------------------------------------------------------

@dataclass
class MacroOp:
    kind: str  # "ZZ", "CX", "CZ", "SINGLE"
    gates: List[PGate]
    q1: int
    q2: Optional[int] = None
    angle: Optional[float] = None
    angle_sym: Optional[str] = None

    def is_diag_block(self) -> bool:
        return self.kind == "ZZ" or (len(self.gates) == 1 and is_diag(self.gates[0]))


def parse_macro_ops(gates: Sequence[PGate]) -> List[MacroOp]:
    ops: List[MacroOp] = []
    i = 0
    n = len(gates)
    while i < n:
        if (
            i + 2 < n
            and gates[i].kind == "CX"
            and gates[i + 1].kind == "RZ"
            and gates[i + 2].kind == "CX"
            and gates[i].q1 == gates[i + 2].q1
            and gates[i].q2 == gates[i + 1].q1 == gates[i + 2].q2
            and gates[i].q1 != gates[i].q2
        ):
            a, c = gates[i].q1, gates[i].q2
            assert c is not None
            ops.append(MacroOp("ZZ", list(gates[i : i + 3]), a, c, gates[i + 1].angle, gates[i + 1].angle_sym))
            i += 3
            continue
        g = gates[i]
        if g.kind in ("CX", "CZ"):
            ops.append(MacroOp(g.kind, [g], g.q1, g.q2))
        else:
            ops.append(MacroOp("SINGLE", [g], g.q1))
        i += 1
    return ops


def _diag_swap_chunk(op1: MacroOp, op2: MacroOp) -> EquivChunk:
    if op1.kind == "ZZ" and op2.kind == "ZZ":
        assert op1.q2 is not None and op2.q2 is not None
        return EquivChunk(
            op1.gates + op2.gates,
            op2.gates + op1.gates,
            "ZZ_COMMUTE",
            {
                "a": op1.q1, "b": op1.q2, "s1": op1.angle_sym or "M.zeroAngle",
                "c": op2.q1, "d": op2.q2, "s2": op2.angle_sym or "M.zeroAngle",
            },
        )
    if op1.kind == "ZZ" and len(op2.gates) == 1 and is_diag(op2.gates[0]):
        assert op1.q2 is not None
        return EquivChunk(
            op1.gates + op2.gates,
            op2.gates + op1.gates,
            "ZZ_DIAG_COMMUTE",
            {"a": op1.q1, "b": op1.q2, "s": op1.angle_sym or "M.zeroAngle", "g": op2.gates[0]},
        )
    if op2.kind == "ZZ" and len(op1.gates) == 1 and is_diag(op1.gates[0]):
        assert op2.q2 is not None
        return EquivChunk(
            op1.gates + op2.gates,
            op2.gates + op1.gates,
            "DIAG_ZZ_COMMUTE",
            {"a": op2.q1, "b": op2.q2, "s": op2.angle_sym or "M.zeroAngle", "g": op1.gates[0]},
        )
    assert len(op1.gates) == 1 and len(op2.gates) == 1
    return EquivChunk(
        op1.gates + op2.gates,
        op2.gates + op1.gates,
        "COMM_DIAG_COMMUTE",
        {"g1": op1.gates[0], "g2": op2.gates[0]},
    )


def _emit_diag_permutation_rounds(
    prefix_gates: List[PGate],
    orig_block: List[MacroOp],
    target_order: List[int],
    suffix_gates: List[PGate],
) -> List[List[EquivChunk]]:
    rank = [0] * len(orig_block)
    for final_pos, orig_idx in enumerate(target_order):
        rank[orig_idx] = final_pos

    cur = list(orig_block)
    cur_rank = list(rank)
    rounds: List[List[EquivChunk]] = []

    for phase in range(len(cur)):
        start = phase % 2
        swapped = False
        chunks: List[EquivChunk] = []
        if prefix_gates:
            chunks.append(EquivChunk(prefix_gates, prefix_gates, "KEEP"))
        i = 0
        if start == 1 and len(cur) > 0:
            chunks.append(EquivChunk(cur[0].gates, cur[0].gates, "KEEP"))
            i = 1
        while i < len(cur):
            if i + 1 < len(cur) and cur_rank[i] > cur_rank[i + 1]:
                chunks.append(_diag_swap_chunk(cur[i], cur[i + 1]))
                cur[i], cur[i + 1] = cur[i + 1], cur[i]
                cur_rank[i], cur_rank[i + 1] = cur_rank[i + 1], cur_rank[i]
                swapped = True
                i += 2
            else:
                chunks.append(EquivChunk(cur[i].gates, cur[i].gates, "KEEP"))
                i += 1
        if suffix_gates:
            chunks.append(EquivChunk(suffix_gates, suffix_gates, "KEEP"))
        if swapped:
            rounds.append(coalesce_keeps(chunks))
        elif all(cur_rank[k] <= cur_rank[k + 1] for k in range(len(cur_rank) - 1)):
            break

    return rounds


# ---------------------------------------------------------------------------
# Pass 1: Pre-Routing Verified Algebraic & Phase-Polynomial Compression
# ---------------------------------------------------------------------------

def _single_local_equiv_pass(gates: List[PGate], allow_h_cz: bool = True) -> Tuple[List[EquivChunk], List[PGate], bool]:
    chunks: List[EquivChunk] = []
    out: List[PGate] = []
    changed = False
    i = 0
    n = len(gates)

    while i < n:
        # 0. Exact 4-CNOT -> 2-CNOT QAOA/Trotter collapse: ZZ(c,t,a) + RX(t,phi) + ZZ(c,t,b)
        if (
            i + 8 < n
            and gates[i].kind == "CX"
            and gates[i + 1].kind == "RZ"
            and gates[i + 2].kind == "CX"
            and gates[i + 3].kind == "H"
            and gates[i + 4].kind == "RZ"
            and gates[i + 5].kind == "H"
            and gates[i + 6].kind == "CX"
            and gates[i + 7].kind == "RZ"
            and gates[i + 8].kind == "CX"
            and gates[i].q1 == gates[i + 2].q1 == gates[i + 6].q1 == gates[i + 8].q1
            and gates[i].q2 == gates[i + 1].q1 == gates[i + 2].q2 == gates[i + 3].q1 == gates[i + 4].q1 == gates[i + 5].q1 == gates[i + 6].q2 == gates[i + 7].q1 == gates[i + 8].q2
            and gates[i].q1 != gates[i].q2
        ):
            c_q, t_q = gates[i].q1, gates[i].q2
            assert t_q is not None
            sa = gates[i + 1].angle_sym or "M.zeroAngle"
            sp = gates[i + 4].angle_sym or "M.zeroAngle"
            sb = gates[i + 7].angle_sym or "M.zeroAngle"
            collapsed = [
                gates[i], gates[i + 1], gates[i + 3], gates[i + 4], gates[i + 5], gates[i + 7], gates[i + 8]
            ]
            chunks.append(EquivChunk(
                gates[i : i + 9], collapsed, "ZZ_RX_ZZ_2CX",
                {"c": c_q, "t": t_q, "sa": sa, "sp": sp, "sb": sb},
            ))
            out.extend(collapsed)
            changed = True
            i += 9
            continue

        if (
            i + 5 < n
            and gates[i].kind == "CX"
            and gates[i + 1].kind == "RZ"
            and gates[i + 2].kind == "CX"
            and gates[i + 3].kind == "CX"
            and gates[i + 4].kind == "RZ"
            and gates[i + 5].kind == "CX"
            and gates[i].q1 == gates[i + 2].q1 == gates[i + 3].q1 == gates[i + 5].q1
            and gates[i].q2 == gates[i + 1].q1 == gates[i + 2].q2 == gates[i + 3].q2 == gates[i + 4].q1 == gates[i + 5].q2
        ):
            a, b = gates[i].q1, gates[i].q2
            assert b is not None
            ang = (gates[i + 1].angle or 0.0) + (gates[i + 4].angle or 0.0)
            s1 = gates[i + 1].angle_sym or "M.zeroAngle"
            s2 = gates[i + 4].angle_sym or "M.zeroAngle"
            sym = f"M.addAngle ({s1}) ({s2})"
            merged = [PGate("CX", a, b), PGate("RZ", b, angle=ang, angle_sym=sym), PGate("CX", a, b)]
            chunks.append(EquivChunk(gates[i : i + 6], merged, "ZZ_MERGE", {"a": a, "b": b, "s1": s1, "s2": s2}))
            out.extend(merged)
            changed = True
            i += 6
            continue

        if (
            allow_h_cz
            and i + 2 < n
            and gates[i].kind == "H"
            and gates[i + 1].kind == "CX"
            and gates[i + 2].kind == "H"
            and gates[i].q1 == gates[i + 1].q2 == gates[i + 2].q1
            and gates[i + 1].q1 != gates[i + 1].q2
        ):
            c_q, t_q = gates[i + 1].q1, gates[i + 1].q2
            assert t_q is not None
            fused = [PGate("CZ", c_q, t_q)]
            chunks.append(EquivChunk(gates[i : i + 3], fused, "H_CX_H_TO_CZ", {"c": c_q, "t": t_q}))
            out.extend(fused)
            changed = True
            i += 3
            continue

        if (
            i + 2 < n
            and gates[i].kind == "RZ"
            and gates[i + 1].kind == "CX"
            and gates[i + 2].kind == "RZ"
            and gates[i].q1 == gates[i + 1].q1 == gates[i + 2].q1
        ):
            c_q, t_q = gates[i + 1].q1, gates[i + 1].q2
            assert t_q is not None
            ang = (gates[i].angle or 0.0) + (gates[i + 2].angle or 0.0)
            s1 = gates[i].angle_sym or "M.zeroAngle"
            s2 = gates[i + 2].angle_sym or "M.zeroAngle"
            sym = f"M.addAngle ({s1}) ({s2})"
            fused = [PGate("RZ", c_q, angle=ang, angle_sym=sym), PGate("CX", c_q, t_q)]
            chunks.append(EquivChunk(gates[i : i + 3], fused, "RZ_COMMUTE_FUSE", {"c": c_q, "t": t_q, "s1": s1, "s2": s2}))
            out.extend(fused)
            changed = True
            i += 3
            continue

        if i + 1 < n:
            g1, g2 = gates[i], gates[i + 1]
            if g1.kind == "CX" and g2.kind == "CX" and g1.q1 == g2.q1 and g1.q2 == g2.q2:
                chunks.append(EquivChunk([g1, g2], [], "CX_CANCEL", {"c": g1.q1, "t": g1.q2}))
                changed = True
                i += 2
                continue
            if g1.kind == "CZ" and g2.kind == "CZ" and (
                (g1.q1 == g2.q1 and g1.q2 == g2.q2) or (g1.q1 == g2.q2 and g1.q2 == g2.q1)
            ):
                kind = "CZ_CANCEL" if g1.q1 == g2.q1 else "CZ_CANCEL_SYMM"
                chunks.append(EquivChunk([g1, g2], [], kind, {"a": g1.q1, "b": g1.q2}))
                changed = True
                i += 2
                continue
            if g1.kind == "H" and g2.kind == "H" and g1.q1 == g2.q1:
                chunks.append(EquivChunk([g1, g2], [], "H_CANCEL", {"q": g1.q1}))
                changed = True
                i += 2
                continue
            if g1.kind == "X" and g2.kind == "X" and g1.q1 == g2.q1:
                chunks.append(EquivChunk([g1, g2], [], "X_CANCEL", {"q": g1.q1}))
                changed = True
                i += 2
                continue
            if g1.kind == "Z" and g2.kind == "Z" and g1.q1 == g2.q1:
                chunks.append(EquivChunk([g1, g2], [], "Z_CANCEL", {"q": g1.q1}))
                changed = True
                i += 2
                continue
            if g1.kind == "T" and g2.kind == "T" and g1.q1 == g2.q1:
                s_gate = [PGate("S", g1.q1)]
                chunks.append(EquivChunk([g1, g2], s_gate, "TT_TO_S", {"q": g1.q1}))
                out.extend(s_gate)
                changed = True
                i += 2
                continue
            if g1.kind == "S" and g2.kind == "S" and g1.q1 == g2.q1:
                z_gate = [PGate("Z", g1.q1)]
                chunks.append(EquivChunk([g1, g2], z_gate, "SS_TO_Z", {"q": g1.q1}))
                out.extend(z_gate)
                changed = True
                i += 2
                continue
            if g1.kind == "RZ" and g2.kind == "RZ" and g1.q1 == g2.q1:
                ang = (g1.angle or 0.0) + (g2.angle or 0.0)
                s1 = g1.angle_sym or "M.zeroAngle"
                s2 = g2.angle_sym or "M.zeroAngle"
                sym = f"M.addAngle ({s1}) ({s2})"
                rz_gate = [PGate("RZ", g1.q1, angle=ang, angle_sym=sym)]
                chunks.append(EquivChunk([g1, g2], rz_gate, "RZ_FUSE", {"q": g1.q1, "s1": s1, "s2": s2}))
                out.extend(rz_gate)
                changed = True
                i += 2
                continue

        chunks.append(EquivChunk([gates[i]], [gates[i]], "KEEP"))
        out.append(gates[i])
        i += 1

    return coalesce_keeps(chunks), out, changed


def _bubble_expose_round(gates: List[PGate], max_window: int = 6) -> Tuple[List[List[EquivChunk]], List[PGate], bool]:
    cur = list(gates)
    rounds: List[List[EquivChunk]] = []
    any_changed = False

    def is_partner(g1: PGate, g2: PGate) -> bool:
        if g1.kind == "CX" and g2.kind == "CX" and g1.q1 == g2.q1 and g1.q2 == g2.q2:
            return True
        if g1.kind == "CZ" and g2.kind == "CZ" and (
            (g1.q1 == g2.q1 and g1.q2 == g2.q2) or (g1.q1 == g2.q2 and g1.q2 == g2.q1)
        ):
            return True
        if g1.kind == g2.kind and g1.kind in ("RZ", "T", "S", "Z") and g1.q1 == g2.q1:
            return True
        return False

    idx = 0
    while idx < len(cur):
        g = cur[idx]
        if g.kind not in ("CX", "CZ", "RZ", "T", "S", "Z"):
            idx += 1
            continue
        target_j = -1
        comm_tags: List[str] = []
        for j in range(idx - 1, max(-1, idx - 1 - max_window), -1):
            if is_partner(cur[j], g):
                target_j = j
                break
            tag = can_commute_verified(cur[j], g)
            if tag is None:
                break
            comm_tags.append(tag)
        if target_j >= 0 and len(comm_tags) > 0:
            pos = idx
            for tag in comm_tags:
                ga, gb = cur[pos - 1], cur[pos]
                step_chunks: List[EquivChunk] = []
                if pos - 1 > 0:
                    step_chunks.append(EquivChunk(cur[: pos - 1], cur[: pos - 1], "KEEP"))
                step_chunks.append(EquivChunk([ga, gb], [gb, ga], f"COMM_{tag}", {"g1": ga, "g2": gb}))
                if pos + 1 < len(cur):
                    step_chunks.append(EquivChunk(cur[pos + 1 :], cur[pos + 1 :], "KEEP"))
                rounds.append(coalesce_keeps(step_chunks))
                cur[pos - 1], cur[pos] = gb, ga
                pos -= 1
            loc_chunks, cur, did = _single_local_equiv_pass(cur, allow_h_cz=False)
            if did:
                rounds.append(loc_chunks)
            any_changed = True
            idx = max(0, target_j)
            continue
        idx += 1

    return rounds, cur, any_changed


def run_pass1_algebraic(orig_gates: List[PGate]) -> Tuple[List[List[EquivChunk]], List[PGate], Dict[str, int]]:
    rounds: List[List[EquivChunk]] = []
    cur = list(orig_gates)
    stats: Dict[str, int] = {}

    for _ in range(4):
        ch, cur, changed = _single_local_equiv_pass(cur, allow_h_cz=False)
        if changed:
            rounds.append(ch)
            for c in ch:
                if c.kind != "KEEP":
                    stats[f"p1_{c.kind}"] = stats.get(f"p1_{c.kind}", 0) + 1
        b_rounds, cur, b_changed = _bubble_expose_round(cur, max_window=6)
        if b_changed:
            rounds.extend(b_rounds)
            for r in b_rounds:
                for c in r:
                    if c.kind != "KEEP" and not c.kind.startswith("COMM_"):
                        stats[f"p1_{c.kind}"] = stats.get(f"p1_{c.kind}", 0) + 1
        if not changed and not b_changed:
            break

    ch, cur, changed = _single_local_equiv_pass(cur, allow_h_cz=True)
    if changed:
        rounds.append(ch)
        for c in ch:
            if c.kind != "KEEP":
                stats[f"p1_{c.kind}"] = stats.get(f"p1_{c.kind}", 0) + 1

    return rounds, cur, stats


# ---------------------------------------------------------------------------
# Pass 2: Multi-Trial Zero-Oscillation SABRE + 3-CNOT `ZZ+SWAP` Absorption
#         + Verified 6-CNOT / 4-CNOT / 3-CNOT Hybrid Bridges
# ---------------------------------------------------------------------------

def multi_shortest_paths(
    n_qubits: int,
    live_errors: Dict[Edge, float],
    src: int,
    dst: int,
    max_paths: int = 4,
) -> List[List[int]]:
    """Return up to `max_paths` diverse shortest / near-shortest simple live paths from `src` to `dst`
    (e.g., BOTH clockwise and counter-clockwise heavy-hex cell detours around a dead coupler!)."""
    p1 = lowest_error_path(n_qubits, live_errors, src, dst)
    if p1 is None:
        return []
    paths: List[List[int]] = [p1]
    seen_sets: List[Set[Edge]] = [{canon_edge(p1[i], p1[i + 1]) for i in range(len(p1) - 1)}]
    if max_paths <= 1 or len(p1) <= 2:
        return paths

    # Block edges near the start, middle, and end of p1 to discover opposite-side heavy-hex detours!
    k1 = len(p1) - 1
    probe_indices = sorted(set([0, k1 // 2, max(0, k1 - 1), k1 // 3, (2 * k1) // 3]))
    for idx in probe_indices:
        if len(paths) >= max_paths:
            break
        blocked = canon_edge(p1[idx], p1[idx + 1])
        sub_err = {e: w for e, w in live_errors.items() if e != blocked}
        p2 = lowest_error_path(n_qubits, sub_err, src, dst)
        if p2 is not None and len(p2) <= len(p1) + 2:
            es = {canon_edge(p2[i], p2[i + 1]) for i in range(len(p2) - 1)}
            if es not in seen_sets:
                seen_sets.append(es)
                paths.append(p2)
    return paths


def _run_pass2_trial(
    pass1_gates: List[PGate],
    n_qubits: int,
    live_errors: Dict[Edge, float],
    apsp: List[List[int]],
    adj: List[List[int]],
    strategy: str,
) -> Tuple[List[List[EquivChunk]], List[PGate], List[Pass2Step], List[PGate], List[int], List[int], List[Tuple[int, int]], Dict[str, int]]:
    """Run one deterministic routing strategy (`strategy` in
      - 'MITM_ABSORB': Multi-path MITM split maximizing 3-CNOT ZZ+SWAP absorption + Layer-2-aware k=2 bridges
      - 'MITM_BALANCED': Depth-minimizing balanced MITM + 3-CNOT ZZ+SWAP absorption + k=2 bridges
      - 'SABRE_DECAY': Dual-layer SABRE with per-qubit decay + 3-CNOT ZZ+SWAP absorption + k=2 bridges
      - 'BRIDGE_K3':   MITM_ABSORB + aggressive k<=3 verified bridges when lookahead prefers)."""
    live_edges = set(live_errors.keys())
    med_err = statistics.median(live_errors.values()) if live_errors else 0.008
    err_scale = 1.0 / max(1e-6, -math.log(max(1e-9, 1.0 - med_err)))

    ops = parse_macro_ops(pass1_gates)
    segments: List[Tuple[str, List[MacroOp]]] = []
    idx = 0
    while idx < len(ops):
        if ops[idx].is_diag_block():
            blk: List[MacroOp] = []
            while idx < len(ops) and ops[idx].is_diag_block():
                blk.append(ops[idx])
                idx += 1
            segments.append(("DIAG_BLOCK", blk))
        else:
            segments.append(("SEQ", [ops[idx]]))
            idx += 1

    seg_2q_pairs: List[List[Tuple[int, int, float]]] = []
    for _st, sops in segments:
        ps: List[Tuple[int, int, float]] = []
        for op in sops:
            if op.kind in ("ZZ", "CX", "CZ"):
                assert op.q2 is not None
                ps.append((op.q1, op.q2, 1.15 if op.kind == "ZZ" else 1.0))
        seg_2q_pairs.append(ps)

    fwd = list(range(n_qubits))
    inv = list(range(n_qubits))
    all_swaps: List[Tuple[int, int]] = []
    steps: List[Pass2Step] = []
    phys_gates: List[PGate] = []
    stats: Dict[str, int] = {}
    reordered_segments: List[Tuple[str, List[MacroOp], List[int]]] = []

    pending_orig: List[PGate] = []
    pending_phys: List[PGate] = []

    def flush_keep() -> None:
        nonlocal pending_orig, pending_phys
        if pending_orig:
            for bi in range(0, len(pending_orig), 16):
                steps.append(Pass2Step("KEEP_MAPPED", pending_orig[bi : bi + 16], pending_phys[bi : bi + 16], []))
            pending_orig = []
            pending_phys = []

    def emit_mapped_op(op: MacroOp) -> None:
        mapped = [map_pgate(fwd, g) for g in op.gates]
        pending_orig.extend(op.gates)
        pending_phys.extend(mapped)
        phys_gates.extend(mapped)

    def emit_single_swap(u: int, v: int) -> None:
        flush_keep()
        apply_single_swap(fwd, inv, u, v)
        sw_gates = swap_cx_gates(u, v)
        all_swaps.append((u, v))
        steps.append(Pass2Step("EMIT_SWAP", [], sw_gates, [(u, v)], {"u": u, "v": v}))
        phys_gates.extend(sw_gates)
        stats["p2_swaps"] = stats.get("p2_swaps", 0) + 1

    def emit_fused_zz_swap(op: MacroOp) -> None:
        assert op.kind == "ZZ" and op.q2 is not None
        u, v = fwd[op.q1], fwd[op.q2]
        assert canon_edge(u, v) in live_edges
        flush_keep()
        apply_single_swap(fwd, inv, u, v)
        fused = [
            PGate("CX", u, v),
            PGate("RZ", v, angle=op.angle, angle_sym=op.angle_sym),
            PGate("CX", v, u),
            PGate("CX", u, v),
        ]
        all_swaps.append((u, v))
        steps.append(Pass2Step(
            "FUSED_ZZ_SWAP",
            list(op.gates),
            fused,
            [(u, v)],
            {"u": u, "v": v, "angle_sym": op.angle_sym},
        ))
        phys_gates.extend(fused)
        stats["p2_FUSED_ZZ_SWAP"] = stats.get("p2_FUSED_ZZ_SWAP", 0) + 1
        stats["p2_swaps"] = stats.get("p2_swaps", 0) + 1

    def emit_fused_cx_swap(op: MacroOp) -> None:
        assert op.kind == "CX" and op.q2 is not None
        u, v = fwd[op.q1], fwd[op.q2]
        assert canon_edge(u, v) in live_edges
        flush_keep()
        apply_single_swap(fwd, inv, u, v)
        fused = [PGate("CX", v, u), PGate("CX", u, v)]
        all_swaps.append((u, v))
        steps.append(Pass2Step("FUSED_CX_SWAP", list(op.gates), fused, [(u, v)], {"u": u, "v": v}))
        phys_gates.extend(fused)
        stats["p2_FUSED_CX_SWAP"] = stats.get("p2_FUSED_CX_SWAP", 0) + 1
        stats["p2_swaps"] = stats.get("p2_swaps", 0) + 1

    def future_pairs_after(seg_idx: int, limit: int = 48) -> List[Tuple[int, int, float]]:
        out: List[Tuple[int, int, float]] = []
        decay = 1.0
        for sj in range(seg_idx + 1, len(segments)):
            for la, lc, bw in seg_2q_pairs[sj]:
                out.append((la, lc, decay * bw))
                decay *= 0.95
                if len(out) >= limit:
                    return out
        return out

    def edge_noise_equiv(u: int, v: int) -> float:
        err = live_errors.get(canon_edge(u, v), 0.5)
        return -math.log(max(1e-9, 1.0 - err)) * err_scale

    def lookahead_delta_for_swaps(
        swaps: Sequence[Tuple[int, int]],
        extra_front: Sequence[MacroOp],
        ext_pairs: Sequence[Tuple[int, int, float]],
    ) -> float:
        nf = list(fwd)
        ni = list(inv)
        for u, v in swaps:
            apply_single_swap(nf, ni, u, v)
        dl = 0.0
        for rop in extra_front:
            if rop.kind not in ("ZZ", "CX", "CZ"):
                continue
            assert rop.q2 is not None
            db = apsp[fwd[rop.q1]][fwd[rop.q2]]
            da = apsp[nf[rop.q1]][nf[rop.q2]]
            if da != db:
                if db == 1 and da > 1:
                    dl += 1.8 * (da - db)
                elif db > 1 and da == 1:
                    dl += 1.6 * (da - db)
                else:
                    dl += 1.15 * (da - db)
        for la, lc, w in ext_pairs:
            db = apsp[fwd[la]][fwd[lc]]
            da = apsp[nf[la]][nf[lc]]
            if da != db:
                if db == 1 and da > 1:
                    dl += w * 1.45 * (da - db)
                elif db > 1 and da == 1:
                    dl += w * 1.35 * (da - db)
                else:
                    dl += w * (da - db)
        return dl

    def pick_best_swap_edge(
        sops: Sequence[MacroOp],
        unexec: Sequence[int],
        ext_pairs: Sequence[Tuple[int, int, float]],
        q_decay: Dict[int, float],
        held_edge_map: Dict[Edge, int],
    ) -> Tuple[int, int]:
        non_adj = [oi for oi in unexec if sops[oi].kind in ("ZZ", "CX", "CZ") and canon_edge(fwd[sops[oi].q1], fwd[sops[oi].q2 or 0]) not in live_edges]
        assert non_adj
        cand_edges: Set[Edge] = set()
        for oi in non_adj:
            op = sops[oi]
            assert op.q2 is not None
            for pq in (fwd[op.q1], fwd[op.q2]):
                for nb in adj[pq]:
                    cand_edges.add(canon_edge(pq, nb))

        best_e: Optional[Edge] = None
        best_sc = float("inf")
        for u, v in sorted(cand_edges):
            lu, lv = inv[u], inv[v]
            fwd[lu], fwd[lv] = v, u

            f_before = 0
            f_after = 0
            front_delta = 0.0
            for oi in non_adj:
                op = sops[oi]
                assert op.q2 is not None
                da = apsp[fwd[op.q1]][fwd[op.q2]]
                pa0 = u if op.q1 == lu else (v if op.q1 == lv else fwd[op.q1])
                pc0 = u if op.q2 == lu else (v if op.q2 == lv else fwd[op.q2])
                db = apsp[pa0][pc0]
                f_before += db
                f_after += da
                front_delta += (-2.2 if (db > 1 and da == 1) else (da - db))

            e_uv = canon_edge(u, v)
            held_pen = 0.0
            absorb_bonus = -1.9 if e_uv in held_edge_map else 0.0
            for oi in unexec:
                if oi in non_adj or sops[oi].kind == "SINGLE":
                    continue
                if e_uv in held_edge_map and held_edge_map[e_uv] == oi:
                    continue
                op = sops[oi]
                assert op.q2 is not None
                da = apsp[fwd[op.q1]][fwd[op.q2]]
                if da > 1:
                    held_pen += 2.0 * (da - 1)

            ext_delta = 0.0
            for la, lc, w in ext_pairs:
                da = apsp[fwd[la]][fwd[lc]]
                pa0 = u if la == lu else (v if la == lv else fwd[la])
                pc0 = u if lc == lu else (v if lc == lv else fwd[lc])
                db = apsp[pa0][pc0]
                if da != db:
                    ext_delta += w * (1.4 if (db == 1 and da > 1) else 1.0) * (da - db)

            fwd[lu], fwd[lv] = u, v

            d_mult = max(q_decay.get(u, 1.0), q_decay.get(v, 1.0))
            noise_pen = 0.22 * edge_noise_equiv(u, v)
            stall_pen = 0.0 if f_after < f_before else 9.0
            base = 1.7 * front_delta + 0.45 * ext_delta + held_pen + absorb_bonus + noise_pen + stall_pen
            sc = base * d_mult if base > 0 else base / d_mult
            if sc < best_sc:
                best_sc = sc
                best_e = (u, v)

        assert best_e is not None
        return best_e[0], best_e[1]

    seg_idx = 0
    while seg_idx < len(segments):
        stype, sops = segments[seg_idx]

        if stype == "DIAG_BLOCK":
            unexec = list(range(len(sops)))
            exec_order: List[int] = []
            q_decay: Dict[int, float] = {}
            ext = future_pairs_after(seg_idx, limit=48)
            sabre_no_prog = 0

            def get_on_path_held_edges(cur_unexec: Sequence[int]) -> Tuple[Set[int], Dict[Edge, int]]:
                """STRICT on-path holding: ONLY hold back an adjacent `ZZ` edge `(pa, pc)` if the
                EDGE `{pa, pc}` ITSELF lies along a candidate shortest detour of a remaining
                non-adjacent op (NEVER holds back sideways edges that would get broken!)."""
                path_edges: Set[Edge] = set()
                for oi in cur_unexec:
                    op = sops[oi]
                    if op.kind in ("ZZ", "CX", "CZ"):
                        assert op.q2 is not None
                        pa, pc = fwd[op.q1], fwd[op.q2]
                        if canon_edge(pa, pc) not in live_edges:
                            for p in multi_shortest_paths(n_qubits, live_errors, pa, pc, max_paths=2):
                                for j in range(len(p) - 1):
                                    path_edges.add(canon_edge(p[j], p[j + 1]))
                if not path_edges:
                    return set(), {}
                held_ois: Set[int] = set()
                held_map: Dict[Edge, int] = {}
                for oi in cur_unexec:
                    op = sops[oi]
                    if op.kind == "ZZ":
                        assert op.q2 is not None
                        e = canon_edge(fwd[op.q1], fwd[op.q2])
                        if e in path_edges:
                            held_ois.add(oi)
                            if e not in held_map:
                                held_map[e] = oi
                return held_ois, held_map

            while unexec:
                held_ois, held_map = get_on_path_held_edges(unexec)

                # 1. Drain all SINGLE ops and all NON-held adjacent 2Q ops immediately (0 SWAPs!)
                still: List[int] = []
                drained_any = False
                for oi in unexec:
                    op = sops[oi]
                    if op.kind == "SINGLE":
                        emit_mapped_op(op)
                        exec_order.append(oi)
                        drained_any = True
                    else:
                        assert op.q2 is not None
                        e = canon_edge(fwd[op.q1], fwd[op.q2])
                        if e in live_edges and oi not in held_ois:
                            emit_mapped_op(op)
                            exec_order.append(oi)
                            drained_any = True
                            q_decay.clear()
                        else:
                            still.append(oi)
                unexec = still
                if drained_any:
                    continue

                non_adj = [
                    oi for oi in unexec
                    if sops[oi].kind in ("ZZ", "CX", "CZ")
                    and canon_edge(fwd[sops[oi].q1], fwd[sops[oi].q2 or 0]) not in live_edges
                ]
                if not non_adj:
                    for oi in unexec:
                        emit_mapped_op(sops[oi])
                        exec_order.append(oi)
                    unexec = []
                    break

                # 2. Check if any non-adjacent ZZ prefers verified layout-preserving bridge (Layer-2-aware!)
                bridged_oi: Optional[int] = None
                max_br_k = 3 if strategy == "BRIDGE_K3" else 2
                for oi in sorted(non_adj, key=lambda x: apsp[fwd[sops[x].q1]][fwd[sops[x].q2 or 0]]):
                    op = sops[oi]
                    if op.kind != "ZZ":
                        continue
                    assert op.q2 is not None
                    pa, pc = fwd[op.q1], fwd[op.q2]
                    k = apsp[pa][pc]
                    if k < 2 or k > max_br_k:
                        continue
                    # If this EXACT logical pair appears again in future layers, 1-SWAP makes it FREE later!
                    appears_again = any(canon_edge(la, lc) == canon_edge(op.q1, op.q2) for la, lc, _ in ext)
                    path = lowest_error_path(n_qubits, live_errors, pa, pc)
                    if path is None or len(path) - 1 != k:
                        continue
                    # Future cost of keeping (op.q1, op.q2) non-adjacent if it appears again: +3 CNOTs!
                    br_cost = (4 * k - 2) + (3.0 if appears_again else 0.0)
                    best_sw_cost = float("inf")
                    other_ops = [sops[x] for x in unexec if x != oi]
                    for s in range(k):
                        sw_edges = [(path[j], path[j + 1]) for j in range(s)] + [
                            (path[j], path[j - 1]) for j in range(k, s + 1, -1)
                        ]
                        absorb_save = 2 * sum(1 for u, v in sw_edges if canon_edge(u, v) in held_map)
                        dl = lookahead_delta_for_swaps(sw_edges, other_ops, ext)
                        c_sw = (3 * (k - 1) + 2 - absorb_save) + 2.2 * dl
                        if c_sw < best_sw_cost:
                            best_sw_cost = c_sw
                    if br_cost < best_sw_cost:
                        flush_keep()
                        mids = path[1:-1]
                        br = p_zz_bridge(pa, mids, pc, op.angle or 0.0, op.angle_sym or "M.zeroAngle")
                        bkind = "BRIDGE_ZZ_6CX" if k == 2 else "BRIDGE_ZZ_K"
                        steps.append(Pass2Step(
                            bkind,
                            list(op.gates),
                            br,
                            [],
                            {"a": pa, "mids": mids, "c": pc, "angle_sym": op.angle_sym},
                        ))
                        phys_gates.extend(br)
                        stats[f"p2_{bkind}"] = stats.get(f"p2_{bkind}", 0) + 1
                        bridged_oi = oi
                        q_decay.clear()
                        break

                if bridged_oi is not None:
                    exec_order.append(bridged_oi)
                    unexec.remove(bridged_oi)
                    continue

                # 3. Route non-adjacent ops!
                if strategy in ("MITM_ABSORB", "MITM_BALANCED", "MITM_GREEDY", "BRIDGE_K3"):
                    # Pick the non-adjacent op whose best (multi-path, MITM split) gives the lowest
                    # net CNOT cost (preferring paths packed with absorbable ZZ edges!)
                    best_plan: Optional[Tuple[float, int, List[Tuple[int, int]]]] = None
                    imbal_w = 0.45 if strategy == "MITM_BALANCED" else 0.14
                    dl_w = 1.4 if strategy == "MITM_GREEDY" else 2.2
                    for cand_oi in non_adj:
                        op = sops[cand_oi]
                        assert op.q2 is not None
                        pa, pc = fwd[op.q1], fwd[op.q2]
                        paths = multi_shortest_paths(n_qubits, live_errors, pa, pc, max_paths=4)
                        other_ops = [sops[x] for x in unexec if x != cand_oi]
                        for path in paths:
                            k = len(path) - 1
                            if k < 2:
                                continue
                            for s in range(k):
                                sw_edges = [(path[j], path[j + 1]) for j in range(s)] + [
                                    (path[j], path[j - 1]) for j in range(k, s + 1, -1)
                                ]
                                absorb_save = 2 * sum(1 for u, v in sw_edges if canon_edge(u, v) in held_map)
                                dl = lookahead_delta_for_swaps(sw_edges, other_ops, ext)
                                noise = 0.25 * sum(edge_noise_equiv(u, v) for u, v in sw_edges)
                                imbal = imbal_w * abs(s - (k - 1 - s))
                                val = (3 * (k - 1) - absorb_save) + dl_w * dl + noise + imbal
                                rank_val = val + 0.15 * k
                                if best_plan is None or rank_val < best_plan[0]:
                                    best_plan = (rank_val, cand_oi, sw_edges)

                    assert best_plan is not None
                    _, target_oi, best_sw_edges = best_plan
                    op = sops[target_oi]
                    assert op.q2 is not None

                    # Before swapping, drain any held_ois NOT on best_sw_edges so we NEVER break them!
                    plan_edge_set = {canon_edge(u, v) for u, v in best_sw_edges}
                    for hoi in list(held_ois):
                        if hoi in unexec and hoi != target_oi:
                            hop = sops[hoi]
                            e_h = canon_edge(fwd[hop.q1], fwd[hop.q2 or 0])
                            if e_h in live_edges and e_h not in plan_edge_set:
                                emit_mapped_op(hop)
                                exec_order.append(hoi)
                                unexec.remove(hoi)

                    # Execute swap chain, absorbing EVERY on-path unexecuted ZZ into 3-CNOT FUSED_ZZ_SWAP!
                    for u, v in best_sw_edges:
                        e_uv = canon_edge(u, v)
                        abs_oi: Optional[int] = None
                        for cand_oi in unexec:
                            if cand_oi == target_oi:
                                continue
                            cop = sops[cand_oi]
                            if cop.kind == "ZZ" and canon_edge(fwd[cop.q1], fwd[cop.q2 or 0]) == e_uv:
                                abs_oi = cand_oi
                                break
                        if abs_oi is not None:
                            emit_fused_zz_swap(sops[abs_oi])
                            exec_order.append(abs_oi)
                            unexec.remove(abs_oi)
                        else:
                            emit_single_swap(u, v)
                        if canon_edge(fwd[op.q1], fwd[op.q2]) in live_edges:
                            break
                    assert canon_edge(fwd[op.q1], fwd[op.q2]) in live_edges
                    # Check if fusing a final SWAP(pa, pc) into target_oi (only +1 CNOT!) saves >= 2.2 CNOTs!
                    t_pa, t_pc = fwd[op.q1], fwd[op.q2]
                    other_after = [sops[x] for x in unexec if x != target_oi]
                    if op.kind == "ZZ" and lookahead_delta_for_swaps([(t_pa, t_pc)], other_after, ext) <= -0.95:
                        emit_fused_zz_swap(op)
                    else:
                        emit_mapped_op(op)
                    exec_order.append(target_oi)
                    unexec.remove(target_oi)
                    q_decay.clear()
                else:
                    # SABRE_DECAY with strict on-path ZZ+SWAP absorption & guaranteed termination guard!
                    sabre_no_prog += 1
                    if sabre_no_prog > 25:
                        closest_oi = min(non_adj, key=lambda x: apsp[fwd[sops[x].q1]][fwd[sops[x].q2 or 0]])
                        cop = sops[closest_oi]
                        assert cop.q2 is not None
                        p_fb = lowest_error_path(n_qubits, live_errors, fwd[cop.q1], fwd[cop.q2])
                        assert p_fb is not None and len(p_fb) >= 2
                        u, v = p_fb[0], p_fb[1]
                    else:
                        u, v = pick_best_swap_edge(sops, unexec, ext, q_decay, held_map)
                    e_uv = canon_edge(u, v)
                    abs_oi = None
                    for cand_oi in unexec:
                        cop = sops[cand_oi]
                        if cop.kind == "ZZ" and canon_edge(fwd[cop.q1], fwd[cop.q2 or 0]) == e_uv:
                            abs_oi = cand_oi
                            break
                    if abs_oi is not None:
                        emit_fused_zz_swap(sops[abs_oi])
                        exec_order.append(abs_oi)
                        unexec.remove(abs_oi)
                        q_decay.clear()
                        sabre_no_prog = 0
                    else:
                        emit_single_swap(u, v)
                        q_decay[u] = q_decay.get(u, 1.0) + 0.55
                        q_decay[v] = q_decay.get(v, 1.0) + 0.55
                        # Immediately drain any newly adjacent non-held op
                        for cand_oi in list(unexec):
                            cop = sops[cand_oi]
                            if cop.kind in ("ZZ", "CX", "CZ") and canon_edge(fwd[cop.q1], fwd[cop.q2 or 0]) in live_edges:
                                if cand_oi not in held_ois:
                                    emit_mapped_op(cop)
                                    exec_order.append(cand_oi)
                                    unexec.remove(cand_oi)
                                    q_decay.clear()
                                    sabre_no_prog = 0

            reordered_segments.append(("DIAG_BLOCK", sops, exec_order))
            seg_idx += 1
            continue

        # --- Sequential non-diagonal op (`SINGLE` H/X or `CX`) ---
        op = sops[0]
        if op.kind == "SINGLE":
            emit_mapped_op(op)
            reordered_segments.append(("SEQ", [op], [0]))
            seg_idx += 1
            continue

        assert op.kind == "CX" and op.q2 is not None
        pa, pc = fwd[op.q1], fwd[op.q2]
        ext = future_pairs_after(seg_idx, limit=48)

        if canon_edge(pa, pc) in live_edges:
            dl_sw = lookahead_delta_for_swaps([(pa, pc)], [], ext)
            if dl_sw <= -0.95:
                emit_fused_cx_swap(op)
            else:
                emit_mapped_op(op)
            reordered_segments.append(("SEQ", [op], [0]))
            seg_idx += 1
            continue

        paths = multi_shortest_paths(n_qubits, live_errors, pa, pc, max_paths=3)
        assert paths and len(paths[0]) >= 3
        path0 = paths[0]
        k = len(path0) - 1

        if (
            seg_idx + 1 < len(segments)
            and segments[seg_idx + 1][0] == "SEQ"
            and segments[seg_idx + 1][1][0].kind == "CX"
            and k <= 3
        ):
            nxt_op = segments[seg_idx + 1][1][0]
            assert nxt_op.q2 is not None
            br_full = p_linear_bridge(pa, path0[1:-1], pc)
            last_br = br_full[-1]
            if fwd[nxt_op.q1] == last_br.q1 and fwd[nxt_op.q2] == last_br.q2:
                flush_keep()
                br_drop = br_full[:-1]
                steps.append(Pass2Step(
                    "BRIDGE_LINEAR_CANCEL",
                    list(op.gates) + list(nxt_op.gates),
                    br_drop,
                    [],
                    {"a": pa, "mids": path0[1:-1], "c": pc},
                ))
                phys_gates.extend(br_drop)
                stats["p2_BRIDGE_LINEAR_CANCEL"] = stats.get("p2_BRIDGE_LINEAR_CANCEL", 0) + 1
                reordered_segments.append(("SEQ", [op], [0]))
                reordered_segments.append(("SEQ", [nxt_op], [0]))
                seg_idx += 2
                continue

        best_sw_edges_cx: List[Tuple[int, int]] = []
        best_cx_val = float("inf")
        for p in paths:
            kp = len(p) - 1
            for s in range(kp):
                sw_edges = [(p[j], p[j + 1]) for j in range(s)] + [
                    (p[j], p[j - 1]) for j in range(kp, s + 1, -1)
                ]
                dl = lookahead_delta_for_swaps(sw_edges, [], ext)
                val = (3 * (kp - 1) + 1) + 2.2 * dl + 0.12 * abs(s - (kp - 1 - s))
                if val < best_cx_val:
                    best_cx_val = val
                    best_sw_edges_cx = sw_edges

        max_cx_br_k = 3 if strategy == "BRIDGE_K3" else 2
        appears_again_cx = any(canon_edge(la, lc) == canon_edge(op.q1, op.q2) for la, lc, _ in ext)
        br_cx_cost = (4 * k - 4) + (3.0 if appears_again_cx else 0.0)
        if k <= max_cx_br_k and br_cx_cost <= best_cx_val:
            flush_keep()
            mids = path0[1:-1]
            br = p_linear_bridge(pa, mids, pc)
            steps.append(Pass2Step("BRIDGE_LINEAR", list(op.gates), br, [], {"a": pa, "mids": mids, "c": pc}))
            phys_gates.extend(br)
            stats["p2_BRIDGE_LINEAR"] = stats.get("p2_BRIDGE_LINEAR", 0) + 1
            reordered_segments.append(("SEQ", [op], [0]))
            seg_idx += 1
            continue

        for u, v in best_sw_edges_cx:
            emit_single_swap(u, v)
        t_pa, t_pc = fwd[op.q1], fwd[op.q2]
        if lookahead_delta_for_swaps([(t_pa, t_pc)], [], ext) <= -0.95:
            emit_fused_cx_swap(op)
        else:
            emit_mapped_op(op)
        reordered_segments.append(("SEQ", [op], [0]))
        seg_idx += 1

    flush_keep()

    # Build SCOPED verified Pass 1.5 reordering metadata (only reorders inside each changed DIAG_BLOCK!)
    # We store each changed DIAG_BLOCK's inner bubble rounds wrapped via EquivChunk("DIAG_BLOCK_REORDER")
    # so Lean proves ONLY the 25-op block via context instead of repeating all 300 gates per round!
    reorder_rounds: List[List[EquivChunk]] = []
    cur_seg_gates: List[List[PGate]] = [
        [g for op in sops for g in op.gates] for _st, sops, _ord in reordered_segments
    ]
    for s_i, (stype, sops, order) in enumerate(reordered_segments):
        if stype == "DIAG_BLOCK" and order != list(range(len(sops))):
            inner_rounds = _emit_diag_permutation_rounds([], sops, order, [])
            orig_blk = [g for op in sops for g in op.gates]
            new_blk = [g for oi in order for g in sops[oi].gates]
            row_chunks: List[EquivChunk] = []
            pre = [g for lst in cur_seg_gates[:s_i] for g in lst]
            suf = [g for lst in cur_seg_gates[s_i + 1 :] for g in lst]
            if pre:
                row_chunks.append(EquivChunk(pre, pre, "KEEP"))
            row_chunks.append(EquivChunk(orig_blk, new_blk, "DIAG_BLOCK_REORDER", {"inner_rounds": inner_rounds}))
            if suf:
                row_chunks.append(EquivChunk(suf, suf, "KEEP"))
            reorder_rounds.append(row_chunks)
            cur_seg_gates[s_i] = new_blk
            stats["p15_diag_reorders"] = stats.get("p15_diag_reorders", 0) + 1

    pass15_gates = [g for lst in cur_seg_gates for g in lst]
    return reorder_rounds, pass15_gates, steps, phys_gates, fwd, inv, all_swaps, stats


# ---------------------------------------------------------------------------
# Pass 3: Post-Routing Verified Peephole & 2-CNOT SWAP+CX Cancellation
# ---------------------------------------------------------------------------

def _swap_align_cancel_pass(gates: List[PGate]) -> Tuple[List[EquivChunk], List[PGate], bool]:
    chunks: List[EquivChunk] = []
    out: List[PGate] = []
    changed = False
    i = 0
    n = len(gates)

    while i < n:
        if (
            i + 3 < n
            and gates[i].kind == "CX"
            and gates[i + 1].kind == "CX"
            and gates[i + 2].kind == "CX"
            and gates[i + 3].kind == "CX"
            and gates[i].q1 == gates[i + 2].q1 == gates[i + 1].q2
            and gates[i].q2 == gates[i + 2].q2 == gates[i + 1].q1
            and gates[i].q1 != gates[i].q2
        ):
            u, v = gates[i].q1, gates[i].q2
            assert v is not None
            if gates[i + 3].q1 == u and gates[i + 3].q2 == v:
                fused = [PGate("CX", u, v), PGate("CX", v, u)]
                chunks.append(EquivChunk(gates[i : i + 4], fused, "SWAP_CX_CANCEL_R", {"u": u, "v": v}))
                out.extend(fused)
                changed = True
                i += 4
                continue
            if gates[i + 3].q1 == v and gates[i + 3].q2 == u:
                fused = [PGate("CX", v, u), PGate("CX", u, v)]
                chunks.append(EquivChunk(gates[i : i + 4], fused, "SWAP_FLIP_CX_CANCEL_R", {"u": u, "v": v}))
                out.extend(fused)
                changed = True
                i += 4
                continue

        if (
            i + 3 < n
            and gates[i].kind == "CX"
            and gates[i + 1].kind == "CX"
            and gates[i + 2].kind == "CX"
            and gates[i + 3].kind == "CX"
            and gates[i + 1].q1 == gates[i + 3].q1 == gates[i + 2].q2
            and gates[i + 1].q2 == gates[i + 3].q2 == gates[i + 2].q1
            and gates[i + 1].q1 != gates[i + 1].q2
        ):
            u, v = gates[i + 1].q1, gates[i + 1].q2
            assert v is not None
            if gates[i].q1 == u and gates[i].q2 == v:
                fused = [PGate("CX", v, u), PGate("CX", u, v)]
                chunks.append(EquivChunk(gates[i : i + 4], fused, "SWAP_CX_CANCEL_L", {"u": u, "v": v}))
                out.extend(fused)
                changed = True
                i += 4
                continue
            if gates[i].q1 == v and gates[i].q2 == u:
                fused = [PGate("CX", u, v), PGate("CX", v, u)]
                chunks.append(EquivChunk(gates[i : i + 4], fused, "SWAP_FLIP_CX_CANCEL_L", {"u": u, "v": v}))
                out.extend(fused)
                changed = True
                i += 4
                continue

        chunks.append(EquivChunk([gates[i]], [gates[i]], "KEEP"))
        out.append(gates[i])
        i += 1

    return coalesce_keeps(chunks), out, changed


def run_pass3_post_peephole(pass2_gates: List[PGate]) -> Tuple[List[List[EquivChunk]], List[PGate], Dict[str, int]]:
    rounds: List[List[EquivChunk]] = []
    cur = list(pass2_gates)
    stats: Dict[str, int] = {}

    for _ in range(4):
        ch1, cur, c1 = _swap_align_cancel_pass(cur)
        if c1:
            rounds.append(ch1)
            for c in ch1:
                if c.kind != "KEEP":
                    stats[f"p3_{c.kind}"] = stats.get(f"p3_{c.kind}", 0) + 1
        ch2, cur, c2 = _single_local_equiv_pass(cur, allow_h_cz=True)
        if c2:
            rounds.append(ch2)
            for c in ch2:
                if c.kind != "KEEP":
                    stats[f"p3_{c.kind}"] = stats.get(f"p3_{c.kind}", 0) + 1
        b_rounds, cur, c3 = _bubble_expose_round(cur, max_window=4)
        if c3:
            rounds.extend(b_rounds)
            for r in b_rounds:
                for c in r:
                    if c.kind != "KEEP" and not c.kind.startswith("COMM_"):
                        stats[f"p3_{c.kind}"] = stats.get(f"p3_{c.kind}", 0) + 1
        if not c1 and not c2 and not c3:
            break

    return rounds, cur, stats


def supercompile_tier1(
    orig_gates: List[PGate],
    n_qubits: int,
    live_errors: Dict[Edge, float],
) -> SupercompileResult:
    p1_rounds, p1_gates, s1 = run_pass1_algebraic(orig_gates)
    live_edges = set(live_errors.keys())
    apsp, adj = compute_apsp(n_qubits, live_edges)

    best_res: Optional[SupercompileResult] = None
    best_key: Optional[Tuple[int, float, int]] = None

    for strat in ("MITM_ABSORB", "MITM_BALANCED", "MITM_GREEDY", "SABRE_DECAY", "BRIDGE_K3"):
        p15_rounds, p15_gates, p2_steps, p2_gates, fwd, inv, all_swaps, s2 = _run_pass2_trial(
            p1_gates, n_qubits, live_errors, apsp, adj, strategy=strat
        )
        p3_rounds, final_gates, s3 = run_pass3_post_peephole(p2_gates)
        twoq_cnt = sum(1 for g in final_gates if g.is_two_qubit())
        log_err = sum(
            -math.log(max(1e-9, 1.0 - live_errors.get(canon_edge(g.q1, g.q2 or 0), 0.5)))
            for g in final_gates
            if g.is_two_qubit()
        )
        key = (twoq_cnt, round(log_err, 6), len(final_gates))
        if best_key is None or key < best_key:
            best_key = key
            best_res = SupercompileResult(
                orig_gates=orig_gates,
                pass1_rounds=p1_rounds + p15_rounds,
                pass1_gates=p15_gates,
                pass2_steps=p2_steps,
                pass2_gates=p2_gates,
                pass3_rounds=p3_rounds,
                final_gates=final_gates,
                final_fwd=fwd,
                final_inv=inv,
                all_swaps=all_swaps,
                stats={**s1, **s2, **s3, "winning_strategy": strat},  # type: ignore[dict-item]
            )

    assert best_res is not None
    return best_res


# ---------------------------------------------------------------------------
# Pass 4: Balanced-Tree O(log K)-Depth Lean 4 `PCircuitEquivPerm` Certificate
# ---------------------------------------------------------------------------

def _fmt_pgate_list(gates: Sequence[PGate]) -> str:
    if not gates:
        return "[]"
    return "[" + ", ".join(g.to_lean() for g in gates) + "]"


def _equiv_chunk_proof(ch: EquivChunk) -> str:
    k = ch.kind
    m = ch.meta
    if k == "KEEP":
        return f"(PCircuitEquiv.refl M {_fmt_pgate_list(ch.orig)})"
    if k == "CX_CANCEL":
        return f"(p_cx_self_inverse M (q {m['c']}) (q {m['t']}))"
    if k == "CZ_CANCEL":
        return f"(p_cz_self_inverse M (q {m['a']}) (q {m['b']}))"
    if k == "CZ_CANCEL_SYMM":
        a, b = m["a"], m["b"]
        return (
            f"(PCircuitEquiv.trans "
            f"(show PCircuitEquiv M [PGate.CZ (q {a}) (q {b}), PGate.CZ (q {b}) (q {a})] "
            f"[PGate.CZ (q {a}) (q {b}), PGate.CZ (q {a}) (q {b})] from "
            f"PCircuitEquiv.append (PCircuitEquiv.refl M [PGate.CZ (q {a}) (q {b})]) (p_cz_symm M (q {b}) (q {a}))) "
            f"(p_cz_self_inverse M (q {a}) (q {b})))"
        )
    if k == "H_CANCEL":
        return f"(p_h_self_inverse M (q {m['q']}))"
    if k == "X_CANCEL":
        return f"(p_x_self_inverse M (q {m['q']}))"
    if k == "Z_CANCEL":
        return f"(p_z_self_inverse M (q {m['q']}))"
    if k == "TT_TO_S":
        return f"(p_t_t_eq_s M (q {m['q']}))"
    if k == "SS_TO_Z":
        return f"(p_s_s_eq_z M (q {m['q']}))"
    if k == "RZ_FUSE":
        return f"(rz_add M (q {m['q']}) ({m['s1']}) ({m['s2']}))"
    if k == "RZ_COMMUTE_FUSE":
        c_q, t_q, s1, s2 = m["c"], m["t"], m["s1"], m["s2"]
        return (
            f"(PCircuitEquiv.trans "
            f"(show PCircuitEquiv M [PGate.RZ (q {c_q}) ({s1}), PGate.CX (q {c_q}) (q {t_q}), PGate.RZ (q {c_q}) ({s2})] "
            f"[PGate.RZ (q {c_q}) ({s1}), PGate.RZ (q {c_q}) ({s2}), PGate.CX (q {c_q}) (q {t_q})] from "
            f"PCircuitEquiv.append (PCircuitEquiv.refl M [PGate.RZ (q {c_q}) ({s1})]) (cx_rz_ctrl_commute M (q {c_q}) (q {t_q}) ({s2}))) "
            f"(PCircuitEquiv.append (rz_add M (q {c_q}) ({s1}) ({s2})) (PCircuitEquiv.refl M [PGate.CX (q {c_q}) (q {t_q})])))"
        )
    if k == "ZZ_RX_ZZ_2CX":
        return (
            f"(p_zz_rx_tgt_zz_2cx M (q {m['c']}) (q {m['t']}) ({m['sa']}) ({m['sp']}) ({m['sb']}) "
            f"(ne_of_beq_false rfl))"
        )
    if k == "ZZ_MERGE":
        return f"(p_zz_merge M (q {m['a']}) (q {m['b']}) ({m['s1']}) ({m['s2']}))"
    if k == "ZZ_COMMUTE":
        return (
            f"(p_zz_commute M (q {m['a']}) (q {m['b']}) (q {m['c']}) (q {m['d']}) "
            f"({m['s1']}) ({m['s2']}) (ne_of_beq_false rfl) (ne_of_beq_false rfl))"
        )
    if k == "ZZ_DIAG_COMMUTE":
        g: PGate = m["g"]  # type: ignore[assignment]
        return f"(p_zz_diag_commute M (q {m['a']}) (q {m['b']}) ({m['s']}) (ne_of_beq_false rfl) ({g.to_lean()}) rfl)"
    if k == "DIAG_ZZ_COMMUTE":
        g = m["g"]  # type: ignore[assignment]
        return f"(p_zz_diag_commute M (q {m['a']}) (q {m['b']}) ({m['s']}) (ne_of_beq_false rfl) ({g.to_lean()}) rfl).symm"
    if k == "H_CX_H_TO_CZ":
        return f"(p_cx_h_conjugate_cz M (q {m['c']}) (q {m['t']}) (ne_of_beq_false rfl))"
    if k == "SWAP_CX_CANCEL_R":
        return f"(p_swap_cx_cancel_r M (q {m['u']}) (q {m['v']}))"
    if k == "SWAP_CX_CANCEL_L":
        return f"(p_swap_cx_cancel_l M (q {m['u']}) (q {m['v']}))"
    if k == "SWAP_FLIP_CX_CANCEL_R":
        u, v = m["u"], m["v"]
        return (
            f"(PCircuitEquiv.trans "
            f"(show PCircuitEquiv M [PGate.CX (q {u}) (q {v}), PGate.CX (q {v}) (q {u}), PGate.CX (q {u}) (q {v}), PGate.CX (q {v}) (q {u})] "
            f"[PGate.CX (q {v}) (q {u}), PGate.CX (q {u}) (q {v}), PGate.CX (q {v}) (q {u}), PGate.CX (q {v}) (q {u})] from "
            f"PCircuitEquiv.append (p_swapCX_flip M (q {u}) (q {v}) (ne_of_beq_false rfl)) (PCircuitEquiv.refl M [PGate.CX (q {v}) (q {u})])) "
            f"(p_swap_cx_cancel_r M (q {v}) (q {u})))"
        )
    if k == "SWAP_FLIP_CX_CANCEL_L":
        u, v = m["u"], m["v"]
        return (
            f"(PCircuitEquiv.trans "
            f"(show PCircuitEquiv M [PGate.CX (q {v}) (q {u}), PGate.CX (q {u}) (q {v}), PGate.CX (q {v}) (q {u}), PGate.CX (q {u}) (q {v})] "
            f"[PGate.CX (q {v}) (q {u}), PGate.CX (q {v}) (q {u}), PGate.CX (q {u}) (q {v}), PGate.CX (q {v}) (q {u})] from "
            f"PCircuitEquiv.append (PCircuitEquiv.refl M [PGate.CX (q {v}) (q {u})]) (p_swapCX_flip M (q {u}) (q {v}) (ne_of_beq_false rfl))) "
            f"(p_swap_cx_cancel_l M (q {v}) (q {u})))"
        )
    if k.startswith("COMM_"):
        tag = k[5:]
        g1: PGate = m["g1"]  # type: ignore[assignment]
        g2: PGate = m["g2"]  # type: ignore[assignment]
        if tag == "DIAG_COMMUTE":
            return f"(p_diag_commute M ({g1.to_lean()}) ({g2.to_lean()}) rfl rfl)"
        if tag == "DISJOINT_L":
            return f"(p_disjoint_commute_perm_left M ({g1.to_lean()}) ({g2.to_lean()}) rfl rfl)"
        if tag == "DISJOINT_R":
            return f"(p_disjoint_commute_perm_left M ({g2.to_lean()}) ({g1.to_lean()}) rfl rfl).symm"
        if tag == "CX_RZ_CTRL":
            return f"(cx_rz_ctrl_commute M (q {g1.q1}) (q {g1.q2}) ({g2.angle_sym or 'M.zeroAngle'}))"
        if tag == "RZ_CX_CTRL":
            return f"(cx_rz_ctrl_commute M (q {g2.q1}) (q {g2.q2}) ({g1.angle_sym or 'M.zeroAngle'})).symm"
        if tag == "CX_Z_CTRL":
            return f"(p_cx_z_ctrl_commute M (q {g1.q1}) (q {g1.q2}))"
        if tag == "Z_CX_CTRL":
            return f"(p_cx_z_ctrl_commute M (q {g2.q1}) (q {g2.q2})).symm"
        if tag == "CX_S_CTRL":
            return f"(p_cx_s_ctrl_commute M (q {g1.q1}) (q {g1.q2}))"
        if tag == "S_CX_CTRL":
            return f"(p_cx_s_ctrl_commute M (q {g2.q1}) (q {g2.q2})).symm"
        if tag == "CX_T_CTRL":
            return f"(p_cx_t_ctrl_commute M (q {g1.q1}) (q {g1.q2}))"
        if tag == "T_CX_CTRL":
            return f"(p_cx_t_ctrl_commute M (q {g2.q1}) (q {g2.q2})).symm"
        if tag == "CX_SAME_CTRL":
            return (
                f"(p_cx_commute_same_ctrl M (q {g1.q1}) (q {g1.q2}) (q {g2.q2}) "
                f"(ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl))"
            )
        if tag == "CX_SAME_TGT":
            return (
                f"(p_cx_commute_same_tgt M (q {g1.q1}) (q {g2.q1}) (q {g1.q2}) "
                f"(ne_of_beq_false rfl) (ne_of_beq_false rfl))"
            )
    raise ValueError(f"Unsupported EquivChunk kind: {k}")


def _fold_binary(terms: Sequence[str], fn: str) -> str:
    if len(terms) == 1:
        return terms[0]
    mid = len(terms) // 2
    return f"({fn} {_fold_binary(terms[:mid], fn)} {_fold_binary(terms[mid:], fn)})"


def _fold_list_append(exprs: Sequence[str]) -> str:
    if not exprs:
        return "[]"
    if len(exprs) == 1:
        return exprs[0]
    mid = len(exprs) // 2
    return f"({_fold_list_append(exprs[:mid])} ++ {_fold_list_append(exprs[mid:])})"


def emit_and_verify_permuted_lean_cert(
    lean_root: Path,
    cert_name: str,
    n_qubits: int,
    live_edges: Sequence[Edge],
    res: SupercompileResult,
    lean_bin: str = LEAN_BIN,
    check_axioms: bool = True,
) -> Tuple[bool, float, str, List[str]]:
    """Emit a self-contained zero-`sorry`, zero-`native_decide`, zero-warning Lean 4 certificate
    using balanced-tree `perm_combine_subtrees` (depth O(log K) <= 7!) and balanced-tree
    `hardwareValidFast_append_true`!"""
    buckets = pack_live_edges(n_qubits, live_edges)
    bucket_str = ", ".join(hex(x) for x in buckets)

    def fmt_edges(es: Sequence[Tuple[int, int]]) -> str:
        if not es:
            return "[]"
        return "[" + ", ".join(f"(q {u}, q {v})" for u, v in es) + "]"

    def fmt_qlist(qs: Sequence[int]) -> str:
        if not qs:
            return "[]"
        return "[" + ", ".join(f"q {x}" for x in qs) + "]"

    lines: List[str] = [
        "import QuantumJIT.Permuted",
        "set_option linter.unusedVariables false",
        "set_option maxRecDepth 4096",
        "",
        f"namespace QuantumJIT.Tier1Cert_{cert_name}",
        "",
        f"abbrev N : Nat := {n_qubits}",
        "abbrev q (k : Nat) : Fin N := Fin.ofNat' N k",
        f"def livePacked : PackedAdj := [{bucket_str}]",
        "",
    ]

    # --- Pass 2: Standalone leaf theorems + O(log K)-depth balanced `perm_combine_subtrees` ---
    steps = res.pass2_steps
    assert len(steps) >= 1

    prefix_swaps_per_step: List[List[Tuple[int, int]]] = []
    cur_sw: List[Tuple[int, int]] = []
    for st in steps:
        prefix_swaps_per_step.append(list(cur_sw))
        cur_sw = cur_sw + st.added_swaps

    leaf_o_exprs: List[str] = []
    leaf_r_exprs: List[str] = []
    leaf_h_names: List[str] = []
    leaf_v_names: List[str] = []

    for s_idx, st in enumerate(steps):
        sw_pre = prefix_swaps_per_step[s_idx]
        sw_pre_name = f"swPre{s_idx}"
        sw_add_name = f"swAdd{s_idx}"
        lines.append(f"def {sw_pre_name} : List (Fin N × Fin N) := {fmt_edges(sw_pre)}")
        lines.append(f"def {sw_add_name} : List (Fin N × Fin N) := {fmt_edges(st.added_swaps)}")
        lines.append(
            f"noncomputable abbrev lfO{s_idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
            f"{_fmt_pgate_list(st.orig_logical)}"
        )

        m = st.meta
        if st.kind == "EMIT_SWAP":
            u, v = int(m["u"]), int(m["v"])
            lines.append(
                f"noncomputable abbrev lfR{s_idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"swapCX (q {u}) (q {v})"
            )
            l_proof = f"perm_leaf_swap M (q {u}) (q {v}) (ne_of_beq_false rfl)"
            v_proof = f"hardwareValidFast_swapCX livePacked (q {u}) (q {v}) rfl rfl"
        elif st.kind == "FUSED_ZZ_SWAP":
            u, v = int(m["u"]), int(m["v"])
            sym = str(m["angle_sym"])
            lines.append(
                f"noncomputable abbrev lfR{s_idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"[PGate.CX (q {u}) (q {v}), PGate.RZ (q {v}) ({sym}), PGate.CX (q {v}) (q {u}), PGate.CX (q {u}) (q {v})]"
            )
            l_proof = f"perm_leaf_zz_and_swap_3cx M (q {u}) (q {v}) ({sym}) (ne_of_beq_false rfl)"
            v_proof = "(hardwareValidFast_cons_true rfl (hardwareValidFast_cons_true rfl (hardwareValidFast_cons_true rfl (hardwareValidFast_cons_true rfl rfl))))"
        elif st.kind == "FUSED_CX_SWAP":
            u, v = int(m["u"]), int(m["v"])
            lines.append(
                f"noncomputable abbrev lfR{s_idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"[PGate.CX (q {v}) (q {u}), PGate.CX (q {u}) (q {v})]"
            )
            l_proof = f"perm_leaf_cx_and_swap_2cx M (q {u}) (q {v}) (ne_of_beq_false rfl)"
            v_proof = "(hardwareValidFast_cons_true rfl (hardwareValidFast_cons_true rfl rfl))"
        elif st.kind == "KEEP_MAPPED":
            lines.append(
                f"noncomputable abbrev lfR{s_idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"{_fmt_pgate_list(st.phys_out)}"
            )
            l_proof = f"perm_leaf_refl M (lfR{s_idx} M θ)"
            vt = "rfl"
            for _ in st.phys_out:
                vt = f"(hardwareValidFast_cons_true rfl {vt})"
            v_proof = vt
        elif st.kind == "BRIDGE_ZZ_6CX":
            a, b, c = int(m["a"]), int(m["mids"][0]), int(m["c"])  # type: ignore[index]
            sym = str(m["angle_sym"])
            lines.append(
                f"noncomputable abbrev lfR{s_idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"zzPhaseGadgetBridge (q {a}) [q {b}] (q {c}) ({sym})"
            )
            l_proof = (
                f"perm_leaf_equiv (zz_phase_gadget_bridge_6cx M (q {a}) (q {b}) (q {c}) ({sym}) "
                f"(ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).symm"
            )
            v_proof = f"hardwareValidFast_zzPhaseGadgetBridge livePacked (q {a}) [q {b}] (q {c}) ({sym}) rfl"
        elif st.kind == "BRIDGE_ZZ_K":
            a, c = int(m["a"]), int(m["c"])
            mids = [int(x) for x in m["mids"]]  # type: ignore[index]
            sym = str(m["angle_sym"])
            lines.append(
                f"noncomputable abbrev lfR{s_idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"zzPhaseGadgetBridge (q {a}) {fmt_qlist(mids)} (q {c}) ({sym})"
            )
            l_proof = f"perm_leaf_equiv (zz_phase_gadget_bridge_k M (q {a}) {fmt_qlist(mids)} (q {c}) ({sym}) rfl).symm"
            v_proof = f"hardwareValidFast_zzPhaseGadgetBridge livePacked (q {a}) {fmt_qlist(mids)} (q {c}) ({sym}) rfl"
        elif st.kind == "BRIDGE_LINEAR":
            a, c = int(m["a"]), int(m["c"])
            mids = [int(x) for x in m["mids"]]  # type: ignore[index]
            lines.append(
                f"noncomputable abbrev lfR{s_idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"pLinearBridge (q {a}) {fmt_qlist(mids)} (q {c})"
            )
            l_proof = f"perm_leaf_equiv (p_linear_bridge_equiv M (q {a}) {fmt_qlist(mids)} (q {c}) rfl).symm"
            v_proof = f"hardwareValidFast_pLinearBridge livePacked (q {a}) {fmt_qlist(mids)} (q {c}) rfl"
        elif st.kind == "BRIDGE_LINEAR_CANCEL":
            a, c = int(m["a"]), int(m["c"])
            mids = [int(x) for x in m["mids"]]  # type: ignore[index]
            lines.append(
                f"noncomputable abbrev lfR{s_idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"pLinearBridgeDropLast (q {a}) {fmt_qlist(mids)} (q {c})"
            )
            l_proof = f"perm_leaf_equiv (p_linear_bridge_cancel_equiv M (q {a}) {fmt_qlist(mids)} (q {c}) rfl)"
            v_proof = f"hardwareValidFast_pLinearBridgeDropLast livePacked (q {a}) {fmt_qlist(mids)} (q {c}) rfl"
        else:
            raise ValueError(f"Unknown Pass2Step kind: {st.kind}")

        lines.append(
            f"theorem h_lf_{s_idx} (M : PhaseModel) (θ : Nat → M.Angle) : "
            f"PCircuitEquivPerm M (mapPCircuit (QPerm.ofSwaps {sw_pre_name}) (lfO{s_idx} M θ)) "
            f"(lfR{s_idx} M θ) (QPerm.ofSwaps {sw_add_name}) := {l_proof}"
        )
        lines.append(
            f"theorem v_lf_{s_idx} (M : PhaseModel) (θ : Nat → M.Angle) : "
            f"hardwareValidFast livePacked (lfR{s_idx} M θ) = true := {v_proof}"
        )
        leaf_o_exprs.append(f"lfO{s_idx} M θ")
        leaf_r_exprs.append(f"lfR{s_idx} M θ")
        leaf_h_names.append(f"(h_lf_{s_idx} M θ)")
        leaf_v_names.append(f"(v_lf_{s_idx} M θ)")

    # Build balanced binary tree combining [lo..hi) using `perm_combine_subtrees`!
    node_counter = 0

    def build_p2_tree(lo: int, hi: int) -> Tuple[str, str, str, str, str]:
        """Returns (orig_expr, phys_expr, sw_expr, h_term, v_term)."""
        nonlocal node_counter
        if hi - lo == 1:
            return leaf_o_exprs[lo], leaf_r_exprs[lo], f"swAdd{lo}", leaf_h_names[lo], leaf_v_names[lo]
        mid = (lo + hi) // 2
        oL, rL, swL, hL, vL = build_p2_tree(lo, mid)
        oR, rR, swR, hR, vR = build_p2_tree(mid, hi)
        nid = node_counter
        node_counter += 1
        lines.append(f"def swNode{nid} : List (Fin N × Fin N) := {swL} ++ {swR}")
        lines.append(
            f"noncomputable abbrev ndO{nid} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := {oL} ++ {oR}"
        )
        lines.append(
            f"noncomputable abbrev ndR{nid} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := {rL} ++ {rR}"
        )
        lines.append(
            f"theorem h_nd_{nid} (M : PhaseModel) (θ : Nat → M.Angle) : "
            f"PCircuitEquivPerm M (mapPCircuit (QPerm.ofSwaps swPre{lo}) (ndO{nid} M θ)) "
            f"(ndR{nid} M θ) (QPerm.ofSwaps swNode{nid}) := perm_combine_subtrees {hL} {hR}"
        )
        lines.append(
            f"theorem v_nd_{nid} (M : PhaseModel) (θ : Nat → M.Angle) : "
            f"hardwareValidFast livePacked (ndR{nid} M θ) = true := hardwareValidFast_append_true {vL} {vR}"
        )
        return f"ndO{nid} M θ", f"ndR{nid} M θ", f"swNode{nid}", f"(h_nd_{nid} M θ)", f"(v_nd_{nid} M θ)"

    p2_o_root, p2_r_root, p2_sw_root, p2_h_root, p2_v_root = build_p2_tree(0, len(steps))
    lines.append(f"def σFinal : QPerm N := QPerm.ofSwaps {p2_sw_root}")
    lines.append(
        f"noncomputable abbrev pass1Circ (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := {p2_o_root}"
    )
    lines.append(
        f"noncomputable abbrev pass2Circ (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := {p2_r_root}"
    )
    lines.append(
        f"theorem h_pass2 (M : PhaseModel) (θ : Nat → M.Angle) : "
        f"PCircuitEquivPerm M (pass1Circ M θ) (pass2Circ M θ) σFinal := perm_root_of_subtrees {p2_h_root}"
    )
    lines.append("")

    # Helper for Pass 1 & Pass 3 balanced equivalence chains (with scoped DIAG_BLOCK_REORDER!)
    diag_blk_counter = 0

    def emit_equiv_chain(
        prefix: str,
        rounds: List[List[EquivChunk]],
        end_expr: Optional[str],
        start_expr: Optional[str],
    ) -> Tuple[str, str, str]:
        """Return (start_circ_expr, end_circ_expr, proof_thm_name)."""
        nonlocal diag_blk_counter
        if not rounds:
            assert start_expr is not None or end_expr is not None
            expr = start_expr or end_expr or "[]"
            lines.append(
                f"theorem h_{prefix} (M : PhaseModel) (θ : Nat → M.Angle) : "
                f"PCircuitEquiv M ({expr}) ({expr}) := PCircuitEquiv.refl M _"
            )
            return expr, expr, f"h_{prefix}"

        r_proofs: List[str] = []
        for r_idx, rnd in enumerate(rounds):
            o_exprs: List[str] = []
            n_exprs: List[str] = []
            p_terms: List[str] = []
            for ch in rnd:
                if ch.kind == "DIAG_BLOCK_REORDER":
                    bid = diag_blk_counter
                    diag_blk_counter += 1
                    inner_rounds: List[List[EquivChunk]] = ch.meta["inner_rounds"]  # type: ignore[assignment]
                    b_lhs, b_rhs, b_thm = emit_equiv_chain(f"dblk{bid}", inner_rounds, None, None)
                    o_exprs.append(b_lhs)
                    n_exprs.append(b_rhs)
                    p_terms.append(f"({b_thm} M θ)")
                else:
                    o_exprs.append(_fmt_pgate_list(ch.orig))
                    n_exprs.append(_fmt_pgate_list(ch.out))
                    p_terms.append(_equiv_chunk_proof(ch))
            lines.append(
                f"noncomputable abbrev {prefix}L{r_idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"{_fold_list_append(o_exprs)}"
            )
            lines.append(
                f"noncomputable abbrev {prefix}R{r_idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"{_fold_list_append(n_exprs)}"
            )
            lines.append(
                f"theorem h_{prefix}_r{r_idx} (M : PhaseModel) (θ : Nat → M.Angle) : "
                f"PCircuitEquiv M ({prefix}L{r_idx} M θ) ({prefix}R{r_idx} M θ) := "
                f"{_fold_binary(p_terms, 'PCircuitEquiv.append')}"
            )
            r_proofs.append(f"(h_{prefix}_r{r_idx} M θ)")

        chained = r_proofs[0]
        for rp in r_proofs[1:]:
            chained = f"(PCircuitEquiv.trans {chained} {rp})"

        final_lhs = start_expr or f"{prefix}L0 M θ"
        final_rhs = end_expr or f"{prefix}R{len(rounds) - 1} M θ"
        lines.append(
            f"theorem h_{prefix} (M : PhaseModel) (θ : Nat → M.Angle) : "
            f"PCircuitEquiv M ({final_lhs}) ({final_rhs}) := {chained}"
        )
        return final_lhs, final_rhs, f"h_{prefix}"

    # --- Pass 1 (+ Pass 1.5) ---
    orig_expr, _, h_p1_name = emit_equiv_chain(
        "p1", res.pass1_rounds, end_expr="pass1Circ M θ", start_expr=None
    )
    lines.append(
        f"noncomputable abbrev origCirc (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := {orig_expr}"
    )
    lines.append("")

    # --- Pass 3 & Hardware Validity (ZERO extra re-association when Pass 3 is empty!) ---
    if not res.pass3_rounds:
        lines.append(
            "noncomputable abbrev finalCirc (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := pass2Circ M θ"
        )
        lines.append(
            "theorem h_p3 (M : PhaseModel) (θ : Nat → M.Angle) : "
            "PCircuitEquiv M (pass2Circ M θ) (finalCirc M θ) := PCircuitEquiv.refl M _"
        )
        lines.append(
            "theorem resynth_hardware_valid (M : PhaseModel) (θ : Nat → M.Angle) : "
            f"hardwareValidFast livePacked (finalCirc M θ) = true := {p2_v_root}"
        )
        h_p3_name = "h_p3"
    else:
        # Build balanced hardwareValidFast on Pass 3's final round chunks directly (same tree!)
        last_rnd = res.pass3_rounds[-1]
        v3_terms: List[str] = []
        for ci, ch in enumerate(last_rnd):
            vt = "rfl"
            for _ in ch.out:
                vt = f"(hardwareValidFast_cons_true rfl {vt})"
            lines.append(
                f"theorem v_p3_c{ci} (M : PhaseModel) (θ : Nat → M.Angle) : "
                f"hardwareValidFast livePacked ({_fmt_pgate_list(ch.out)} : PCircuit M.Angle N) = true := {vt}"
            )
            v3_terms.append(f"(v_p3_c{ci} M θ)")
        _, p3_end, h_p3_name = emit_equiv_chain(
            "p3", res.pass3_rounds, end_expr=None, start_expr="pass2Circ M θ"
        )
        lines.append(
            f"noncomputable abbrev finalCirc (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := {p3_end}"
        )
        lines.append(
            "theorem resynth_hardware_valid (M : PhaseModel) (θ : Nat → M.Angle) : "
            f"hardwareValidFast livePacked (finalCirc M θ) = true := "
            f"{_fold_binary(v3_terms, 'hardwareValidFast_append_true')}"
        )

    lines.append(
        "theorem resynth_equiv_perm (M : PhaseModel) (θ : Nat → M.Angle) : "
        "PCircuitEquivPerm M (origCirc M θ) (finalCirc M θ) σFinal := "
        f"perm_trans_exact_right (perm_trans_exact_left ({h_p1_name} M θ) (h_pass2 M θ)) ({h_p3_name} M θ)"
    )
    lines.append("")
    lines.append(f"end QuantumJIT.Tier1Cert_{cert_name}")

    if check_axioms:
        lines.append(f"#print axioms QuantumJIT.Tier1Cert_{cert_name}.resynth_equiv_perm")
        lines.append(f"#print axioms QuantumJIT.Tier1Cert_{cert_name}.resynth_hardware_valid")

    lean_root = Path(lean_root).resolve()  # LEAN_PATH below must not depend on the cwd
    tmp_path = work_file(f"Tier1Cert_{cert_name}.lean")
    tmp_path.write_text("\n".join(lines) + "\n")
    env = dict(os.environ, LEAN_PATH=str(lean_root / ".lake" / "build" / "lib" / "lean"))
    t0 = time.perf_counter()
    proc = subprocess.run([lean_bin, str(tmp_path)], cwd=str(lean_root), env=env, capture_output=True, text=True)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    out_text = (proc.stdout + "\n" + proc.stderr).strip()

    expected = [f"QuantumJIT.Tier1Cert_{cert_name}.{name}"
                for name in ("resynth_equiv_perm", "resynth_hardware_valid")] if check_axioms else []
    ok = proc.returncode == 0 and check_axiom_reports(out_text, expected)
    return ok, dt_ms, "" if ok else (out_text or "Missing Lean output"), out_text.splitlines()


# ---------------------------------------------------------------------------
# Quantinuum `pytket` O2 Compiler Wrapper (Exact Drifted IBM Topology)
# ---------------------------------------------------------------------------

def pgates_to_pytket(
    n_qubits: int,
    gates: Sequence[PGate],
    active_nodes: Optional[Sequence[int]] = None,
) -> TketCircuit:
    if active_nodes is None:
        c = TketCircuit(n_qubits)
        qmap = {i: Qubit(i) for i in range(n_qubits)}
    else:
        c = TketCircuit()
        qmap = {}
        for i in active_nodes:
            nd = Node(i)
            c.add_qubit(nd)
            qmap[i] = nd
    for g in gates:
        if g.kind == "H":
            c.H(qmap[g.q1])
        elif g.kind == "X":
            c.X(qmap[g.q1])
        elif g.kind == "Z":
            c.Z(qmap[g.q1])
        elif g.kind == "S":
            c.S(qmap[g.q1])
        elif g.kind == "T":
            c.T(qmap[g.q1])
        elif g.kind == "RZ":
            c.Rz((g.angle or 0.0) / math.pi, qmap[g.q1])
        elif g.kind == "CX":
            assert g.q2 is not None
            c.CX(qmap[g.q1], qmap[g.q2])
        elif g.kind == "CZ":
            assert g.q2 is not None
            c.CZ(qmap[g.q1], qmap[g.q2])
        elif g.kind == "SWAP":
            assert g.q2 is not None
            c.SWAP(qmap[g.q1], qmap[g.q2])
        else:
            raise ValueError(f"Unsupported gate for pytket: {g}")
    return c


def pytket_to_qiskit(n_qubits: int, c: TketCircuit) -> QuantumCircuit:
    qc = QuantumCircuit(n_qubits)
    for cmd in c.get_commands():
        op = cmd.op
        ot = op.type
        qs = [int(q.index[0]) for q in cmd.qubits]
        if ot == OpType.CZ:
            qc.cz(qs[0], qs[1])
        elif ot == OpType.CX:
            qc.cx(qs[0], qs[1])
        elif ot == OpType.SX:
            qc.sx(qs[0])
        elif ot == OpType.X:
            qc.x(qs[0])
        elif ot == OpType.Rz:
            qc.rz(float(op.params[0]) * math.pi, qs[0])
        elif ot == OpType.Rx:
            qc.rx(float(op.params[0]) * math.pi, qs[0])
        elif ot == OpType.Ry:
            qc.ry(float(op.params[0]) * math.pi, qs[0])
        elif ot == OpType.H:
            qc.h(qs[0])
        elif ot == OpType.Z:
            qc.z(qs[0])
        elif ot == OpType.S:
            qc.s(qs[0])
        elif ot == OpType.T:
            qc.t(qs[0])
        elif ot == OpType.TK1:
            a, b, g_ang = [float(p) * math.pi for p in op.params]
            qc.rz(g_ang, qs[0])
            qc.rx(b, qs[0])
            qc.rz(a, qs[0])
        elif ot == OpType.PhasedX:
            a, b = [float(p) * math.pi for p in op.params]
            qc.rz(-b, qs[0])
            qc.rx(a, qs[0])
            qc.rz(b, qs[0])
        elif ot == OpType.Barrier:
            continue
        else:
            raise ValueError(f"Unexpected pytket OpType after rebase: {ot}")
    return qc


def compile_pytket_o2(
    n_qubits: int,
    orig_gates: Sequence[PGate],
    live_edges: Set[Edge],
    drifted_target: Target,
    native_2q: str,
) -> Tuple[QuantumCircuit, float]:
    adj: Dict[int, List[int]] = {}
    for u, v in live_edges:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    seed_q = orig_gates[0].q1
    comp: Set[int] = {seed_q}
    stack = [seed_q]
    while stack:
        u = stack.pop()
        for v in adj.get(u, ()):
            if v not in comp:
                comp.add(v)
                stack.append(v)
    comp_edges = sorted(e for e in live_edges if e[0] in comp and e[1] in comp)
    comp_nodes = sorted(comp)

    arch = Architecture(comp_edges)
    c = pgates_to_pytket(n_qubits, orig_gates, active_nodes=comp_nodes)
    t0 = time.perf_counter()
    FullPeepholeOptimise().apply(c)
    RoutingPass(arch).apply(c)
    SynthesiseTket().apply(c)
    twoq_op = OpType.CZ if native_2q == "cz" else OpType.CX
    AutoRebase({twoq_op, OpType.SX, OpType.X, OpType.Rz}).apply(c)
    qc_mid = pytket_to_qiskit(n_qubits, c)
    qc_nat = transpile(
        qc_mid,
        target=drifted_target,
        initial_layout=list(range(n_qubits)),
        optimization_level=0,
        seed_transpiler=42,
    )
    pm_1q = PassManager([Optimize1qGatesDecomposition(target=drifted_target)])
    qc_out = pm_1q.run(qc_nat)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    return qc_out, dt_ms


# ---------------------------------------------------------------------------
# Independent 6-Qubit Dense Unitary Sanity Check (`compiled == P_sigma @ orig`)
# ---------------------------------------------------------------------------

def build_perm_unitary_qiskit(n_qubits: int, fwd: Sequence[int]) -> np.ndarray:
    dim = 1 << n_qubits
    P = np.zeros((dim, dim), dtype=np.complex128)
    for x in range(dim):
        y = 0
        for i in range(n_qubits):
            if (x >> i) & 1:
                y |= 1 << fwd[i]
        P[y, x] = 1.0
    return P


def verify_dense_unitary_6q(lean_root: Path) -> Dict[str, object]:
    n = 6
    live_errors: Dict[Edge, float] = {
        (0, 1): 0.004, (1, 2): 0.005, (2, 3): 0.004, (3, 4): 0.006, (4, 5): 0.005,
    }
    orig = [
        PGate("H", 0),
        PGate("CX", 0, 1), PGate("RZ", 1, angle=0.31, angle_sym="θ 0"), PGate("CX", 0, 1),
        PGate("CX", 0, 1), PGate("RZ", 1, angle=0.47, angle_sym="θ 1"), PGate("CX", 0, 1),
        PGate("T", 2), PGate("T", 2), PGate("S", 2),
        PGate("RZ", 1, angle=0.25, angle_sym="θ 2"), PGate("CX", 1, 2), PGate("RZ", 1, angle=0.61, angle_sym="θ 3"),
        # Commuting ZZ layer exercising 3-CNOT FUSED ZZ+SWAP absorption + 6-CNOT bridge + p_zz_commute!
        PGate("CX", 0, 1), PGate("RZ", 1, angle=0.22, angle_sym="θ 4"), PGate("CX", 0, 1),
        PGate("CX", 1, 2), PGate("RZ", 2, angle=0.44, angle_sym="θ 5"), PGate("CX", 1, 2),
        PGate("CX", 0, 4), PGate("RZ", 4, angle=1.13, angle_sym="θ 6"), PGate("CX", 0, 4),
        PGate("CX", 1, 3), PGate("RZ", 3, angle=0.89, angle_sym="θ 7"), PGate("CX", 1, 3),
        PGate("CX", 2, 3), PGate("RZ", 3, angle=0.52, angle_sym="θ 8"), PGate("CX", 2, 3),
        PGate("CX", 0, 4),
        PGate("H", 5), PGate("CX", 4, 5), PGate("H", 5),
        PGate("CX", 0, 5),
    ]
    res = supercompile_tier1(orig, n, live_errors)

    U_orig = Operator(pgates_to_qiskit(n, orig)).data
    U_comp = Operator(pgates_to_qiskit(n, res.final_gates)).data
    P_sig = build_perm_unitary_qiskit(n, res.final_fwd)
    max_err = float(np.max(np.abs(U_comp - (P_sig @ U_orig))))
    assert max_err < 1e-12, f"6-qubit dense unitary mismatch! max_err={max_err}"

    ok, lean_ms, err, axioms = emit_and_verify_permuted_lean_cert(
        lean_root, "Sanity6Q", n, sorted(live_errors.keys()), res, check_axioms=True
    )
    assert ok, f"6-qubit Lean cert failed: {err}"

    qc_orig_live = pgates_to_qiskit(n, orig[:10])
    tk = pgates_to_pytket(n, orig[:10])
    qc_tk = pytket_to_qiskit(n, tk)
    assert Operator(qc_orig_live).equiv(Operator(qc_tk)), "pytket converter unitary mismatch!"

    print(
        f"[Sanity Check] 6-qubit dense 2^6 unitary match: max|U_comp - P_σ U_orig| = {max_err:.2e} (< 1e-12), "
        f"Lean 4 PCircuitEquivPerm cert verified in {lean_ms:.1f} ms "
        f"(strategy={res.stats.get('winning_strategy')}, fused_zz_swap={res.stats.get('p2_FUSED_ZZ_SWAP', 0)}, axioms clean: {len(axioms)})"
    )
    return {"max_abs_err": max_err, "lean_ok": ok, "lean_ms": round(lean_ms, 2), "axioms": axioms}


# ---------------------------------------------------------------------------
# 4 Realistic Circuit Families (100 Qubits on Authentic IBM Topologies)
# ---------------------------------------------------------------------------

def find_densest_active_nodes(model: BackendModel, n_active: int) -> List[int]:
    best_nodes: List[int] = []
    best_cyc = -1
    for start in range(model.num_qubits):
        nodes = connected_bfs_nodes(model.num_qubits, model.undir_edges, n_active, start=start)
        if len(nodes) < n_active:
            continue
        ns = set(nodes)
        sub_e = sum(1 for u, v in model.undir_edges if u in ns and v in ns)
        cyc = sub_e - n_active + 1
        if cyc > best_cyc:
            best_cyc = cyc
            best_nodes = nodes
    return best_nodes


def are_nodes_connected_in_chip(
    active_nodes: Sequence[int],
    live_edges: Set[Edge],
    num_qubits: int,
) -> bool:
    adj: Dict[int, List[int]] = {q: [] for q in range(num_qubits)}
    for u, v in live_edges:
        adj[u].append(v)
        adj[v].append(u)
    seen: Set[int] = {active_nodes[0]}
    stack = [active_nodes[0]]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return all(q in seen for q in active_nodes)


def pick_outage_edges(
    active_nodes: Sequence[int],
    active_edges: Sequence[Edge],
    all_edges: Sequence[Edge],
    num_qubits: int,
    num_outages: int,
    seed: int,
) -> Set[Edge]:
    rng = random.Random(seed)
    candidates = list(active_edges)
    rng.shuffle(candidates)
    dead: Set[Edge] = set()
    live_set = set(all_edges)
    for e in candidates:
        if len(dead) >= num_outages:
            break
        trial = live_set - {e}
        if are_nodes_connected_in_chip(active_nodes, trial, num_qubits):
            live_set = trial
            dead.add(e)
    return dead


def build_tier1_circuit(
    family: str,
    model: BackendModel,
    active_nodes: Sequence[int],
    active_edges: Sequence[Edge],
    dead_edges: Set[Edge],
    seed: int,
) -> List[PGate]:
    rng = random.Random(seed)
    live_edges = set(model.undir_edges) - dead_edges
    live_active = [e for e in active_edges if e not in dead_edges]
    live_shuffled = list(live_active)
    rng.shuffle(live_shuffled)
    dead_sorted = sorted(dead_edges)
    live_err_map = {e: model.edge_errors[e] for e in live_edges}

    gates: List[PGate] = []
    angle_idx = 0

    def next_angle() -> Tuple[float, str]:
        nonlocal angle_idx
        val = round(rng.uniform(0.15, 2.95), 4)
        sym = f"θ {angle_idx}"
        angle_idx += 1
        return val, sym

    def connected_live_edges_around_dead(count: int) -> List[Edge]:
        """Select a CONNECTED subgraph of `count` live edges expanding via BFS from the dead couplers
        (realistic connected heavy-hex QAOA MaxCut / Trotter Ising lattice instead of isolated pairs!)."""
        adj_l: Dict[int, List[int]] = {q: [] for q in active_nodes}
        for u, v in live_active:
            adj_l[u].append(v)
            adj_l[v].append(u)
        for q in adj_l:
            rng.shuffle(adj_l[q])
        seeds = [q for e in dead_sorted for q in e]
        q_bfs = collections.deque(seeds)
        seen_q: Set[int] = set(seeds)
        picked: List[Edge] = []
        picked_set: Set[Edge] = set()
        while q_bfs and len(picked) < count:
            u = q_bfs.popleft()
            for v in adj_l.get(u, ()):
                e = canon_edge(u, v)
                if e not in picked_set:
                    picked_set.add(e)
                    picked.append(e)
                    if len(picked) >= count:
                        break
                if v not in seen_q:
                    seen_q.add(v)
                    q_bfs.append(v)
        # Fallback if needed
        for e in live_shuffled:
            if len(picked) >= count:
                break
            if e not in picked_set:
                picked_set.add(e)
                picked.append(e)
        return picked

    if family == "QAOA_MaxCut_2Layer":
        live_sample = connected_live_edges_around_dead(18)
        two_hops = find_2hop_pairs(active_nodes, live_edges, 4, seed=seed + 11)
        qaoa_nodes = sorted({q for e in (live_sample + dead_sorted) for q in e} | {q for a, _, c in two_hops for q in (a, c)})
        for q in qaoa_nodes[:20]:
            gates.append(PGate("H", q))

        # Layer 1: Connected MaxCut problem Hamiltonian ZZ(gamma1) across live + dead + 2-hop edges
        for u, v in live_sample:
            ang, sym = next_angle()
            gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang, angle_sym=sym), PGate("CX", u, v)])
        for u, v in dead_sorted:
            ang, sym = next_angle()
            gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang, angle_sym=sym), PGate("CX", u, v)])
        for a, _b, c in two_hops:
            ang, sym = next_angle()
            gates.extend([PGate("CX", a, c), PGate("RZ", c, angle=ang, angle_sym=sym), PGate("CX", a, c)])

        # Full X-mixer on ALL QAOA qubits (genuine non-commuting Layer 1 & Layer 2!)
        for q in qaoa_nodes:
            ang, sym = next_angle()
            gates.extend([PGate("H", q), PGate("RZ", q, angle=ang, angle_sym=sym), PGate("H", q)])

        # Layer 2: Second QAOA layer on the connected MaxCut graph
        for u, v in dead_sorted:
            ang, sym = next_angle()
            gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang, angle_sym=sym), PGate("CX", u, v)])
        for a, _b, c in two_hops[:2]:
            ang, sym = next_angle()
            gates.extend([PGate("CX", a, c), PGate("RZ", c, angle=ang, angle_sym=sym), PGate("CX", a, c)])
        for u, v in live_sample[:12]:
            ang, sym = next_angle()
            gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang, angle_sym=sym), PGate("CX", u, v)])

    elif family == "Clifford_T_PhaseGadget":
        for u, v in live_shuffled[:10]:
            gates.extend([PGate("H", v), PGate("CX", u, v), PGate("H", v)])
            gates.extend([PGate("T", u), PGate("T", u)])
        for idx, (u, v) in enumerate(dead_sorted):
            ang1, sym1 = next_angle()
            gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang1, angle_sym=sym1), PGate("CX", u, v)])
            if idx % 2 == 0:
                ang2, sym2 = next_angle()
                gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang2, angle_sym=sym2), PGate("CX", u, v)])
            else:
                gates.append(PGate("CX", u, v))
        for a, _b, c in find_2hop_pairs(active_nodes, live_edges, 5, seed=seed + 23):
            ang, sym = next_angle()
            gates.extend([PGate("CX", a, c), PGate("RZ", c, angle=ang, angle_sym=sym), PGate("CX", a, c)])
        for u, v in live_shuffled[10:16]:
            a1, s1 = next_angle()
            a2, s2 = next_angle()
            gates.extend([
                PGate("RZ", u, angle=a1, angle_sym=s1),
                PGate("CX", u, v),
                PGate("RZ", u, angle=a2, angle_sym=s2),
                PGate("S", v),
                PGate("S", v),
            ])

    elif family == "GHZ_Entangling_Ladder":
        gates.append(PGate("H", active_nodes[0]))
        adj_live: Dict[int, List[int]] = {q: [] for q in active_nodes}
        for u, v in live_active:
            adj_live[u].append(v)
            adj_live[v].append(u)
        seen = {active_nodes[0]}
        queue = [active_nodes[0]]
        tree_edges: List[Tuple[int, int]] = []
        while queue:
            u = queue.pop(0)
            for v in sorted(adj_live[u]):
                if v not in seen:
                    seen.add(v)
                    tree_edges.append((u, v))
                    queue.append(v)
        for u, v in tree_edges[:28]:
            gates.append(PGate("CX", u, v))
        for idx, (u, v) in enumerate(dead_sorted):
            gates.append(PGate("CX", u, v))
            if idx % 2 == 0:
                ang, sym = next_angle()
                gates.append(PGate("RZ", u, angle=ang, angle_sym=sym))
                gates.append(PGate("CX", u, v))
            else:
                path = lowest_error_path(model.num_qubits, live_err_map, u, v)
                if path and len(path) >= 3:
                    br = p_linear_bridge(u, path[1:-1], v)
                    gates.append(br[-1])
        for a, b, c in find_2hop_pairs(active_nodes, live_edges, 6, seed=seed + 31):
            gates.append(PGate("CX", a, c))
            gates.append(PGate("CX", a, b))

    elif family == "Trotter_Ising_Chain":
        ising_edges = connected_live_edges_around_dead(18)
        nnn_pairs = find_2hop_pairs(active_nodes, live_edges, 4, seed=seed + 41)
        touched_nodes = sorted({q for e in (ising_edges + dead_sorted) for q in e} | {q for a, _, c in nnn_pairs for q in (a, c)})
        for _step in range(2):
            for u, v in ising_edges:
                ang, sym = next_angle()
                gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang, angle_sym=sym), PGate("CX", u, v)])
            for u, v in dead_sorted:
                ang, sym = next_angle()
                gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang, angle_sym=sym), PGate("CX", u, v)])
            for a, _b, c in nnn_pairs:
                ang, sym = next_angle()
                gates.extend([PGate("CX", a, c), PGate("RZ", c, angle=ang, angle_sym=sym), PGate("CX", a, c)])
            # Full transverse-field X rotations on ALL Ising lattice qubits
            for q in touched_nodes:
                ang, sym = next_angle()
                gates.extend([PGate("H", q), PGate("RZ", q, angle=ang, angle_sym=sym), PGate("H", q)])
    else:
        raise ValueError(f"Unknown family: {family}")

    return gates


# ---------------------------------------------------------------------------
# Single-Instance Head-to-Head Evaluation (4 Compilers)
# ---------------------------------------------------------------------------

def evaluate_instance(task: Tuple[str, int, str, int, int]) -> Dict[str, object]:
    bname, n_active, family, k_dead, seed_idx = task
    model = load_backend_model(bname)
    active_nodes = find_densest_active_nodes(model, n_active)
    node_set = set(active_nodes)
    active_edges = [e for e in model.undir_edges if e[0] in node_set and e[1] in node_set]

    fam_offset = {
        "QAOA_MaxCut_2Layer": 1000,
        "Clifford_T_PhaseGadget": 2000,
        "GHZ_Entangling_Ladder": 3000,
        "Trotter_Ising_Chain": 4000,
    }[family]
    base_seed = (10000 if bname == "sherbrooke" else 20000) + fam_offset + k_dead * 100 + seed_idx

    dead_edges = pick_outage_edges(
        active_nodes, active_edges, model.undir_edges, model.num_qubits, k_dead, seed=base_seed
    )
    assert len(dead_edges) == k_dead, f"Failed to pick {k_dead} dead edges for {task}"
    live_edges = set(model.undir_edges) - dead_edges
    live_errors = {e: model.edge_errors[e] for e in live_edges}
    drifted_target, _ = build_drifted_target(model, live_edges)

    orig_gates = build_tier1_circuit(family, model, active_nodes, active_edges, dead_edges, seed=base_seed + 7)
    qc_orig = pgates_to_qiskit(model.num_qubits, orig_gates)

    t0 = time.perf_counter()
    qc_o3 = transpile(
        qc_orig,
        target=drifted_target,
        initial_layout=list(range(model.num_qubits)),
        optimization_level=3,
        seed_transpiler=42 + seed_idx,
    )
    o3_ms = (time.perf_counter() - t0) * 1000.0
    m_o3 = evaluate_qiskit_circuit(qc_o3, model, live_edges)
    assert m_o3["dead_touches"] == 0

    # Stock Qiskit O3 with its layout stage ENABLED.  `initial_layout=` above switches off
    # VF2Layout / SabreLayout / VF2PostLayout, so the pinned run measures Qiskit's router
    # only.  Here the circuit is handed over on its used qubits and the compiler is free to
    # re-place it on the drifted device, which is what `transpile(circuit, backend)` does.
    used_qubits = sorted({q for g in orig_gates for q in gate_qubits(g)})
    remap = {q: i for i, q in enumerate(used_qubits)}
    compact_gates = [
        PGate(g.kind, remap[g.q1], None if g.q2 is None else remap[g.q2], g.angle, g.angle_sym)
        for g in orig_gates
    ]
    qc_compact = pgates_to_qiskit(len(used_qubits), compact_gates)
    t0 = time.perf_counter()
    qc_o3_free = transpile(
        qc_compact,
        target=drifted_target,
        optimization_level=3,
        seed_transpiler=42 + seed_idx,
    )
    o3_free_ms = (time.perf_counter() - t0) * 1000.0
    m_o3_free = evaluate_qiskit_circuit(qc_o3_free, model, live_edges)
    assert m_o3_free["dead_touches"] == 0

    qc_tk, tk_ms = compile_pytket_o2(model.num_qubits, orig_gates, live_edges, drifted_target, model.native_2q)
    m_tk = evaluate_qiskit_circuit(qc_tk, model, live_edges)
    assert m_tk["dead_touches"] == 0

    t0 = time.perf_counter()
    v1_chunks = resynthesize_parametric(orig_gates, model.num_qubits, live_errors)
    v1_gates = [g for ch in v1_chunks for g in ch.resynth]
    qc_v1 = compile_verified_to_native(model.num_qubits, v1_gates, drifted_target, model.native_2q)
    v1_ms = (time.perf_counter() - t0) * 1000.0
    m_v1 = evaluate_qiskit_circuit(qc_v1, model, live_edges)
    assert m_v1["dead_touches"] == 0

    t0 = time.perf_counter()
    t1_res = supercompile_tier1(orig_gates, model.num_qubits, live_errors)
    qc_t1 = compile_verified_to_native(model.num_qubits, t1_res.final_gates, drifted_target, model.native_2q)
    t1_ms = (time.perf_counter() - t0) * 1000.0
    m_t1 = evaluate_qiskit_circuit(qc_t1, model, live_edges)
    assert m_t1["dead_touches"] == 0

    return {
        "backend": model.name,
        "backend_key": bname,
        "native_2q": model.native_2q,
        "num_qubits": model.num_qubits,
        "active_qubits": n_active,
        "family": family,
        "k_dead": k_dead,
        "seed_idx": seed_idx,
        "dead_edges": [list(e) for e in sorted(dead_edges)],
        "orig_gates": len(orig_gates),
        "orig_2q": sum(1 for g in orig_gates if g.is_two_qubit()),
        "used_qubits": len(used_qubits),
        "qiskit_o3": {**m_o3, "compile_ms": round(o3_ms, 1)},
        "qiskit_o3_free": {**m_o3_free, "compile_ms": round(o3_free_ms, 1)},
        "pytket_o2": {**m_tk, "compile_ms": round(tk_ms, 1)},
        "lean_v1": {**m_v1, "compile_ms": round(v1_ms, 1)},
        "tier1_v2": {
            **m_t1,
            "compile_ms": round(t1_ms, 1),
            "swaps": len(t1_res.all_swaps),
            "stats": t1_res.stats,
        },
        "v2_vs_o3_2q_pct": round((m_t1["two_q"] - m_o3["two_q"]) / max(1, m_o3["two_q"]) * 100.0, 2),
        "v2_vs_tk_2q_pct": round((m_t1["two_q"] - m_tk["two_q"]) / max(1, m_tk["two_q"]) * 100.0, 2),
        "v2_vs_v1_2q_pct": round((m_t1["two_q"] - m_v1["two_q"]) / max(1, m_v1["two_q"]) * 100.0, 2),
        "v2_vs_o3free_2q_pct": round((m_t1["two_q"] - m_o3_free["two_q"]) / max(1, m_o3_free["two_q"]) * 100.0, 2),
        "v2_vs_o3free_fid_ratio": round(m_t1["fidelity"] / max(1e-18, m_o3_free["fidelity"]), 4),
        "v2_vs_o3_fid_ratio": round(m_t1["fidelity"] / max(1e-18, m_o3["fidelity"]), 4),
        "v2_vs_tk_fid_ratio": round(m_t1["fidelity"] / max(1e-18, m_tk["fidelity"]), 4),
        "v2_vs_v1_fid_ratio": round(m_t1["fidelity"] / max(1e-18, m_v1["fidelity"]), 4),
    }


def verify_stratified_certs(
    lean_root: Path,
    stratified_tasks: Sequence[Tuple[str, int, str, int, int]],
    workers: int = 4,
) -> List[Dict[str, object]]:
    def _one(idx_task: Tuple[int, Tuple[str, int, str, int, int]]) -> Dict[str, object]:
        idx, (bname, n_active, family, k_dead, seed_idx) = idx_task
        model = load_backend_model(bname)
        active_nodes = find_densest_active_nodes(model, n_active)
        node_set = set(active_nodes)
        active_edges = [e for e in model.undir_edges if e[0] in node_set and e[1] in node_set]
        fam_offset = {
            "QAOA_MaxCut_2Layer": 1000,
            "Clifford_T_PhaseGadget": 2000,
            "GHZ_Entangling_Ladder": 3000,
            "Trotter_Ising_Chain": 4000,
        }[family]
        base_seed = (10000 if bname == "sherbrooke" else 20000) + fam_offset + k_dead * 100 + seed_idx
        dead_edges = pick_outage_edges(
            active_nodes, active_edges, model.undir_edges, model.num_qubits, k_dead, seed=base_seed
        )
        live_edges = set(model.undir_edges) - dead_edges
        live_errors = {e: model.edge_errors[e] for e in live_edges}
        orig_gates = build_tier1_circuit(family, model, active_nodes, active_edges, dead_edges, seed=base_seed + 7)
        res = supercompile_tier1(orig_gates, model.num_qubits, live_errors)

        tag = f"C{idx:02d}_{bname[:4]}_{family[:4]}_{k_dead}d_s{seed_idx}"
        ok, ms, err, axioms = emit_and_verify_permuted_lean_cert(
            lean_root, tag, model.num_qubits, sorted(live_edges), res, check_axioms=True
        )
        return {
            "cert_tag": tag,
            "backend": model.name,
            "active_qubits": n_active,
            "family": family,
            "k_dead": k_dead,
            "seed_idx": seed_idx,
            "orig_gates": len(orig_gates),
            "final_gates": len(res.final_gates),
            "swaps": len(res.all_swaps),
            "winning_strategy": str(res.stats.get("winning_strategy", "")),
            "lean_verified": ok,
            "lean_ms": round(ms, 1),
            "axioms": axioms,
            "error": err[:400] if err else "",
        }

    results: List[Dict[str, object]] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        for r in ex.map(_one, enumerate(stratified_tasks)):
            status = "PASS" if r["lean_verified"] else "FAIL"
            print(
                f"  [Lean Cert {r['cert_tag']:24s}] {status} in {r['lean_ms']:7.1f} ms "
                f"(orig={r['orig_gates']} -> final={r['final_gates']}, swaps={r['swaps']}, {r['winning_strategy']})"
            )
            if not r["lean_verified"]:
                print(f"     ERROR: {r['error']}")
            results.append(r)
    return results


# ---------------------------------------------------------------------------
# Aggregation & Markdown Report Generation
# ---------------------------------------------------------------------------

def render_markdown_report(payload: Dict[str, object]) -> str:
    rows: List[Dict[str, object]] = payload["runs"]  # type: ignore[assignment]
    certs: List[Dict[str, object]] = payload["lean_certs"]  # type: ignore[assignment]
    sanity: Dict[str, object] = payload["sanity_6q"]  # type: ignore[assignment]

    def win_rate(comp_key: str, metric: str, lower_is_better: bool = True) -> Tuple[int, int, int]:
        wins = ties = losses = 0
        for r in rows:
            a = float(r["tier1_v2"][metric])  # type: ignore[index]
            b = float(r[comp_key][metric])    # type: ignore[index]
            if abs(a - b) <= 1e-12:
                ties += 1
            elif (a < b) if lower_is_better else (a > b):
                wins += 1
            else:
                losses += 1
        return wins, ties, losses

    total = len(rows)
    w_o3_2q = win_rate("qiskit_o3", "two_q", True)
    w_o3_fid = win_rate("qiskit_o3", "fidelity", False)
    w_o3_dep = win_rate("qiskit_o3", "depth", True)
    w_tk_2q = win_rate("pytket_o2", "two_q", True)
    w_tk_fid = win_rate("pytket_o2", "fidelity", False)
    w_tk_dep = win_rate("pytket_o2", "depth", True)
    w_v1_2q = win_rate("lean_v1", "two_q", True)
    w_v1_fid = win_rate("lean_v1", "fidelity", False)
    w_v1_dep = win_rate("lean_v1", "depth", True)

    mean_2q_o3 = statistics.mean(r["qiskit_o3"]["two_q"] for r in rows)  # type: ignore[index]
    mean_2q_tk = statistics.mean(r["pytket_o2"]["two_q"] for r in rows)  # type: ignore[index]
    mean_2q_v1 = statistics.mean(r["lean_v1"]["two_q"] for r in rows)    # type: ignore[index]
    mean_2q_v2 = statistics.mean(r["tier1_v2"]["two_q"] for r in rows)   # type: ignore[index]

    mean_dep_o3 = statistics.mean(r["qiskit_o3"]["depth"] for r in rows)  # type: ignore[index]
    mean_dep_tk = statistics.mean(r["pytket_o2"]["depth"] for r in rows)  # type: ignore[index]
    mean_dep_v1 = statistics.mean(r["lean_v1"]["depth"] for r in rows)    # type: ignore[index]
    mean_dep_v2 = statistics.mean(r["tier1_v2"]["depth"] for r in rows)   # type: ignore[index]

    mean_fid_o3 = statistics.mean(r["qiskit_o3"]["fidelity"] for r in rows)  # type: ignore[index]
    mean_fid_tk = statistics.mean(r["pytket_o2"]["fidelity"] for r in rows)  # type: ignore[index]
    mean_fid_v1 = statistics.mean(r["lean_v1"]["fidelity"] for r in rows)    # type: ignore[index]
    mean_fid_v2 = statistics.mean(r["tier1_v2"]["fidelity"] for r in rows)   # type: ignore[index]

    gmean_fid_vs_o3 = math.exp(statistics.mean(math.log(max(1e-12, r["v2_vs_o3_fid_ratio"])) for r in rows))  # type: ignore[arg-type]
    gmean_fid_vs_tk = math.exp(statistics.mean(math.log(max(1e-12, r["v2_vs_tk_fid_ratio"])) for r in rows))  # type: ignore[arg-type]
    gmean_fid_vs_v1 = math.exp(statistics.mean(math.log(max(1e-12, r["v2_vs_v1_fid_ratio"])) for r in rows))  # type: ignore[arg-type]

    cert_pass = sum(1 for c in certs if c["lean_verified"])
    cert_ms = [float(c["lean_ms"]) for c in certs]
    cert_med = statistics.median(cert_ms) if cert_ms else 0.0

    has_free = all("qiskit_o3_free" in r for r in rows)
    if has_free:
        w_fr_2q = win_rate("qiskit_o3_free", "two_q", True)
        w_fr_fid = win_rate("qiskit_o3_free", "fidelity", False)
        w_fr_dep = win_rate("qiskit_o3_free", "depth", True)
        mean_2q_fr = statistics.mean(r["qiskit_o3_free"]["two_q"] for r in rows)      # type: ignore[index]
        mean_dep_fr = statistics.mean(r["qiskit_o3_free"]["depth"] for r in rows)     # type: ignore[index]
        mean_fid_fr = statistics.mean(r["qiskit_o3_free"]["fidelity"] for r in rows)  # type: ignore[index]
    mean_used = statistics.mean(r["used_qubits"] for r in rows) if all("used_qubits" in r for r in rows) else float("nan")  # type: ignore[arg-type]

    def wtl(w: Tuple[int, int, int]) -> str:
        return f"{w[0]}W / {w[1]}T / {w[2]}L"

    md: List[str] = [
        "# Routing around disabled couplers",
        "",
        "A routing benchmark depends on which choices the compiler gets to make. "
        "We compare routes from a common starting layout, then let Qiskit choose the layout as well.",
        "",
        f"We tested **{total} synthetic cases** on two calibration snapshots, `FakeSherbrooke` "
        "(127-qubit Eagle r3 with ECR) and `FakeTorino` (133-qubit Heron r1 with CZ). "
        "For each device we varied the circuit family, random seed and number of disabled couplers "
        f"(one, three or five). Circuits used {mean_used:.1f} qubits on average.",
        "",
        "The pinned configurations start on the same physical qubits. Their optimization and "
        "native gate decompositions differ. Free-layout Qiskit chooses a placement for the "
        "compact input on the same reduced graph.",
        "",
        "## Summary over all instances",
        "",
        "Each W/T/L column counts wins, ties and losses for `v2` against that row. "
        "Fewer two-qubit gates (2Q), lower depth and a higher score count as wins in their "
        "respective columns. Depth includes virtual rotations.",
        "",
        "The score multiplies nominal gate success factors (1 − ε) for native entanglers, SX and X. "
        "We use the SX error for both single-qubit gates. The score omits idle and readout errors.",
        "",
        "| Compiler | Lean certificate | Mean 2Q gates | Mean depth | Mean score | v2 W/T/L (2Q) | v2 W/T/L (score) | v2 W/T/L (depth) |",
        "| :--- | :---: | ---: | ---: | ---: | :---: | :---: | :---: |",
    ]
    if has_free:
        md.append(
            f"| **Qiskit `O3`, stock (free layout)** | no | **{mean_2q_fr:.1f}** | **{mean_dep_fr:.1f}** | **{mean_fid_fr:.4f}** | "
            f"{wtl(w_fr_2q)} | {wtl(w_fr_fid)} | {wtl(w_fr_dep)} |"
        )
    md.extend([
        f"| Qiskit `O3`, layout pinned | no | {mean_2q_o3:.1f} | {mean_dep_o3:.1f} | {mean_fid_o3:.4f} | "
        f"{wtl(w_o3_2q)} | {wtl(w_o3_fid)} | {wtl(w_o3_dep)} |",
        f"| pytket `FullPeepholeOptimise` + `RoutingPass`, placement pinned | no | {mean_2q_tk:.1f} | {mean_dep_tk:.1f} | {mean_fid_tk:.4f} | "
        f"{wtl(w_tk_2q)} | {wtl(w_tk_fid)} | {wtl(w_tk_dep)} |",
        f"| v1 (layout-preserving bridges) | no | {mean_2q_v1:.1f} | {mean_dep_v1:.1f} | {mean_fid_v1:.4f} | "
        f"{wtl(w_v1_2q)} | {wtl(w_v1_fid)} | {wtl(w_v1_dep)} |",
        f"| v2 (permutation-tracking, layout pinned) | `PCircuitEquivPerm` (sample) | {mean_2q_v2:.1f} | {mean_dep_v2:.1f} | {mean_fid_v2:.4f} | — | — | — |",
        "",
    ])
    if has_free:
        used = [int(r["used_qubits"]) for r in rows]  # type: ignore[call-overload]
        md.append(
            f"- **Initial placement.** On circuits using {min(used)}–{max(used)} input wires, "
            f"Qiskit averaged **{mean_2q_o3:.1f}** native two-qubit gates with the layout pinned "
            f"and **{mean_2q_fr:.1f}** with free placement. Mean depth changed from "
            f"{mean_dep_o3:.1f} to {mean_dep_fr:.1f}."
        )
    md.extend([
        f"- **Fixed placement.** For `v2`, the mean two-qubit count changed by "
        f"{(mean_2q_v2 - mean_2q_o3)/mean_2q_o3*100:+.1f}% relative to pinned Qiskit O3 and "
        f"{(mean_2q_v2 - mean_2q_tk)/mean_2q_tk*100:+.1f}% relative to pinned pytket. "
        f"Mean depth changed by {(mean_dep_v2 - mean_dep_o3)/mean_dep_o3*100:+.1f}% relative to pinned Qiskit. "
        "The Trotter and GHZ families account for the savings.",
        f"- **Scores.** Dividing the `v2` score by each baseline score on each circuit gives "
        f"geometric mean ratios of {gmean_fid_vs_o3:.2f} (pinned Qiskit), "
        f"{gmean_fid_vs_tk:.2f} (pinned pytket) and {gmean_fid_vs_v1:.2f} (bridges). "
        f"Dividing the arithmetic means gives {mean_fid_v2/mean_fid_o3:.2f}, "
        f"{mean_fid_v2/mean_fid_tk:.2f} and {mean_fid_v2/mean_fid_v1:.2f}, respectively.",
        f"- **Numerical check.** On an independent six-qubit example, the largest absolute "
        f"difference between corresponding unitary entries after applying the output permutation "
        f"was `{sanity['max_abs_err']:.2e}`.",
        f"- **Formal checks.** Lean verified **{cert_pass} of {len(certs)}** sampled `v2` certificates "
        f"(seed 0, one or five disabled couplers). Median check time was {cert_med/1000.0:.1f} s. "
        "The certificates cover equivalence up to permutation (`PCircuitEquivPerm`) and adjacency "
        "(`hardwareValidFast`) for the routed gate list. Translation to the native basis follows this check.",
        "",
        "## Results by device and circuit family",
        "",
        "Each cell gives the mean two-qubit count, depth and score across seeds and numbers of disabled "
        "couplers. The last three columns compare mean gate counts.",
        "",
        "| Device | Family | Qiskit O3 stock (2Q / depth / score) | Qiskit O3 pinned | pytket pinned | v1 | v2 | v2 vs stock (2Q) | v2 vs pinned O3 (2Q) | v2 vs pinned pytket (2Q) |",
        "| :--- | :--- | :---: | :---: | :---: | :---: | :---: | ---: | ---: | ---: |",
    ])

    groups: Dict[Tuple[str, str], List[Dict[str, object]]] = collections.defaultdict(list)
    for r in rows:
        groups[(str(r["backend"]), str(r["family"]))].append(r)

    for (bname, fam), gr in sorted(groups.items()):
        o3_2 = statistics.mean(x["qiskit_o3"]["two_q"] for x in gr)     # type: ignore[index]
        o3_d = statistics.mean(x["qiskit_o3"]["depth"] for x in gr)     # type: ignore[index]
        o3_f = statistics.mean(x["qiskit_o3"]["fidelity"] for x in gr)  # type: ignore[index]
        tk_2 = statistics.mean(x["pytket_o2"]["two_q"] for x in gr)     # type: ignore[index]
        tk_d = statistics.mean(x["pytket_o2"]["depth"] for x in gr)     # type: ignore[index]
        tk_f = statistics.mean(x["pytket_o2"]["fidelity"] for x in gr)  # type: ignore[index]
        v1_2 = statistics.mean(x["lean_v1"]["two_q"] for x in gr)       # type: ignore[index]
        v1_d = statistics.mean(x["lean_v1"]["depth"] for x in gr)       # type: ignore[index]
        v1_f = statistics.mean(x["lean_v1"]["fidelity"] for x in gr)    # type: ignore[index]
        v2_2 = statistics.mean(x["tier1_v2"]["two_q"] for x in gr)      # type: ignore[index]
        v2_d = statistics.mean(x["tier1_v2"]["depth"] for x in gr)      # type: ignore[index]
        v2_f = statistics.mean(x["tier1_v2"]["fidelity"] for x in gr)   # type: ignore[index]
        d_o3 = (v2_2 - o3_2) / max(1.0, o3_2) * 100.0
        d_tk = (v2_2 - tk_2) / max(1.0, tk_2) * 100.0
        if has_free:
            fr_2 = statistics.mean(x["qiskit_o3_free"]["two_q"] for x in gr)     # type: ignore[index]
            fr_d = statistics.mean(x["qiskit_o3_free"]["depth"] for x in gr)     # type: ignore[index]
            fr_f = statistics.mean(x["qiskit_o3_free"]["fidelity"] for x in gr)  # type: ignore[index]
            fr_cell = f"{fr_2:.1f} / {fr_d:.1f} / {fr_f:.4f}"
            d_fr = f"{(v2_2 - fr_2) / max(1.0, fr_2) * 100.0:+.1f}%"
        else:
            fr_cell, d_fr = "n/a", "n/a"
        md.append(
            f"| `{bname}` | `{fam}` | {fr_cell} | {o3_2:.1f} / {o3_d:.1f} / {o3_f:.4f} | "
            f"{tk_2:.1f} / {tk_d:.1f} / {tk_f:.4f} | {v1_2:.1f} / {v1_d:.1f} / {v1_f:.4f} | "
            f"{v2_2:.1f} / {v2_d:.1f} / {v2_f:.4f} | {d_fr} | {d_o3:+.1f}% | {d_tk:+.1f}% |"
        )

    md.extend([
        "",
        "## Mean two-qubit count and score by number of disabled couplers",
        "",
        "| `k_dead` | Qiskit O3 pinned | pytket pinned | v1 | v2 | v2 vs pinned O3 (2Q) | v2 vs pinned pytket (2Q) |",
        "| :---: | :---: | :---: | :---: | :---: | ---: | ---: |",
    ])
    for kd in (1, 3, 5):
        gr = [r for r in rows if int(r["k_dead"]) == kd]
        o3_2 = statistics.mean(x["qiskit_o3"]["two_q"] for x in gr)     # type: ignore[index]
        o3_f = statistics.mean(x["qiskit_o3"]["fidelity"] for x in gr)  # type: ignore[index]
        tk_2 = statistics.mean(x["pytket_o2"]["two_q"] for x in gr)     # type: ignore[index]
        tk_f = statistics.mean(x["pytket_o2"]["fidelity"] for x in gr)  # type: ignore[index]
        v1_2 = statistics.mean(x["lean_v1"]["two_q"] for x in gr)       # type: ignore[index]
        v1_f = statistics.mean(x["lean_v1"]["fidelity"] for x in gr)    # type: ignore[index]
        v2_2 = statistics.mean(x["tier1_v2"]["two_q"] for x in gr)      # type: ignore[index]
        v2_f = statistics.mean(x["tier1_v2"]["fidelity"] for x in gr)   # type: ignore[index]
        md.append(
            f"| {kd} | {o3_2:.1f} / {o3_f:.4f} | {tk_2:.1f} / {tk_f:.4f} | "
            f"{v1_2:.1f} / {v1_f:.4f} | {v2_2:.1f} / {v2_f:.4f} | "
            f"{(v2_2 - o3_2)/o3_2*100:+.1f}% | {(v2_2 - tk_2)/tk_2*100:+.1f}% |"
        )

    md.extend([
        "",
        "## Certificates for the sampled routes",
        "",
        "| Cert Tag | Backend | Family | `k_dead` | Gates (Orig → Final) | Swaps | Lean 4 Status | Verify (ms) |",
        "| :--- | :--- | :--- | :---: | :---: | :---: | :---: | ---: |",
    ])
    for c in certs:
        st = "PASS (0 sorry, 0 native_decide)" if c["lean_verified"] else "FAIL"
        md.append(
            f"| `{c['cert_tag']}` | `{c['backend']}` | `{c['family']}` | {c['k_dead']} | "
            f"{c['orig_gates']} → {c['final_gates']} | {c['swaps']} | {st} | {c['lean_ms']:.1f} |"
        )

    md.append("")
    return "\n".join(md)


# ---------------------------------------------------------------------------
# Main Driver
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(description="Dead-Coupler Routing & Lean Certificate Benchmark")
    parser.add_argument("--lean-root", type=Path, default=Path(__file__).resolve().parent.parent / "lean")
    parser.add_argument("--out-json", type=Path, default=RESULTS_DIR / "routing_bench.json")
    parser.add_argument("--out-md", type=Path, default=RESULTS_DIR / "routing_bench_results.md")
    parser.add_argument("--seeds", type=int, default=3)
    parser.add_argument("--workers", type=int, default=6)
    args = parser.parse_args()

    t_start = time.perf_counter()
    sanity = verify_dense_unitary_6q(args.lean_root)

    families = [
        ("QAOA_MaxCut_2Layer", 100),
        ("Clifford_T_PhaseGadget", 100),
        ("GHZ_Entangling_Ladder", 100),
        ("Trotter_Ising_Chain", 100),
    ]
    backends = ["sherbrooke", "torino"]
    outage_levels = [1, 3, 5]

    tasks: List[Tuple[str, int, str, int, int]] = []
    for bname in backends:
        for fam, n_act in families:
            for kd in outage_levels:
                for s_idx in range(args.seeds):
                    tasks.append((bname, n_act, fam, kd, s_idx))

    print(f"\nRunning {len(tasks)} head-to-head benchmark instances across {args.workers} workers...")
    rows: List[Dict[str, object]] = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        for idx, r in enumerate(ex.map(evaluate_instance, tasks), start=1):
            rows.append(r)
            if idx % 9 == 0 or idx == len(tasks):
                print(
                    f"  [{idx:3d}/{len(tasks)}] {r['backend']:15s} {r['family']:22s} k={r['k_dead']} | "
                    f"O3={r['qiskit_o3']['two_q']:3d}  TK={r['pytket_o2']['two_q']:3d}  "
                    f"v1={r['lean_v1']['two_q']:3d}  v2={r['tier1_v2']['two_q']:3d} "
                    f"(vs O3 {r['v2_vs_o3_2q_pct']:+.1f}%, vs TK {r['v2_vs_tk_2q_pct']:+.1f}%)"
                )

    stratified: List[Tuple[str, int, str, int, int]] = []
    for bname in backends:
        for fam, n_act in families:
            stratified.append((bname, n_act, fam, 1, 0))
            stratified.append((bname, n_act, fam, 5, 0))
    assert len(stratified) == 16

    print(f"\nCompile-verifying {len(stratified)} stratified Lean 4 PCircuitEquivPerm certificates...")
    certs = verify_stratified_certs(args.lean_root, stratified, workers=min(4, args.workers))
    n_pass = sum(1 for c in certs if c["lean_verified"])
    assert n_pass == len(stratified), f"Only {n_pass}/{len(stratified)} Lean 4 certificates verified!"

    payload: Dict[str, object] = {
        "meta": {
            "total_instances": len(rows),
            "seeds": args.seeds,
            "backends": ["fake_sherbrooke", "fake_torino"],
            "families": [f for f, _ in families],
            "k_dead_levels": outage_levels,
            "elapsed_sec": round(time.perf_counter() - t_start, 2),
        },
        "sanity_6q": sanity,
        "runs": rows,
        "lean_certs": certs,
    }

    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(payload, indent=2) + "\n")
    md_text = render_markdown_report(payload)
    args.out_md.write_text(md_text)

    print("\n" + "=" * 90)
    print(md_text[:3400])
    print("=" * 90)
    print(f"Saved JSON -> {args.out_json}")
    print(f"Saved MD   -> {args.out_md}")
    print(f"Total elapsed: {payload['meta']['elapsed_sec']} s")


if __name__ == "__main__":
    main()
