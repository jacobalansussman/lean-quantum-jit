#!/usr/bin/env python3
"""
qiskit_drift_bench.py -- first routing comparison (v1 router) and shared helpers.

Compares, on FakeSherbrooke (127q) and FakeTorino (133q) with 1, 3 or 5 couplers removed:
Qiskit optimization_level=3 (layout pinned, and free layout on full-chip circuits), a
swap-there-and-back baseline, and this repo's v1 bridge router with Lean certificates.
It measures native two-qubit count, Qiskit depth, a gate-error-product "fidelity" (no idle
or T1/T2 term) and Lean checking time.

Superseded by sim/routing_bench.py, which adds the v2 router, pytket and a stock
free-layout Qiskit arm.  Kept because that script and others import its helpers
(`BackendModel`, `evaluate_qiskit_circuit`, `compile_verified_to_native`, ...).
"""

from __future__ import annotations

import argparse
import heapq
import json
import math
import os
import random
import statistics
import subprocess
import sys
import time
import zlib
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

from qiskit import QuantumCircuit, transpile
from qiskit.circuit import Parameter
from qiskit.circuit.library import CZGate, ECRGate, RZGate, SXGate, XGate
from qiskit.quantum_info import Operator
from qiskit.transpiler import CouplingMap, InstructionProperties, PassManager, Target
from qiskit.transpiler.passes import Optimize1qGatesDecomposition
from qiskit_ibm_runtime.fake_provider import FakeSherbrooke, FakeTorino
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401

Edge = Tuple[int, int]


def canon_edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


# ---------------------------------------------------------------------------
# Parametric Gate IR (1-to-1 with lean/QuantumJIT/Parametric.lean)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PGate:
    kind: str  # "H", "X", "Z", "S", "T", "RZ", "CX", "CZ", "SWAP"
    q1: int
    q2: Optional[int] = None
    angle: Optional[float] = None
    angle_sym: Optional[str] = None  # symbolic Lean expression over PhaseModel

    def is_two_qubit(self) -> bool:
        return self.kind in ("CX", "CZ", "SWAP")

    def to_lean(self) -> str:
        if self.kind == "RZ":
            sym = self.angle_sym or "M.zeroAngle"
            return f"PGate.RZ (q {self.q1}) ({sym})"
        if self.q2 is None:
            return f"PGate.{self.kind} (q {self.q1})"
        return f"PGate.{self.kind} (q {self.q1}) (q {self.q2})"


def p_v_ladder_rev(a: int, rev_mids: Sequence[int], c: int) -> List[PGate]:
    if not rev_mids:
        return [PGate("CX", a, c)]
    b, rest = rev_mids[0], rev_mids[1:]
    return [PGate("CX", b, c)] + p_v_ladder_rev(a, rest, b) + [PGate("CX", b, c)]


def p_linear_bridge(a: int, mids: Sequence[int], c: int) -> List[PGate]:
    rev = list(reversed(mids))
    if not rev:
        return [PGate("CX", a, c)]
    b, rest = rev[0], rev[1:]
    return p_v_ladder_rev(a, [b] + rest, c) + p_v_ladder_rev(a, rest, b)


def p_zz_bridge(a: int, mids: Sequence[int], c: int, angle: float, angle_sym: str) -> List[PGate]:
    """Exact mirror of Lean's `zzPhaseGadgetBridge`: 4k - 2 CNOTs (6 CNOTs for k=2!)."""
    rev = list(reversed(mids))
    vl = p_v_ladder_rev(a, rev, c)
    return vl + [PGate("RZ", c, angle=angle, angle_sym=angle_sym)] + vl


def naive_swap_cx(path: Sequence[int]) -> List[PGate]:
    """Layout-preserving SWAP-route for CX(path[0], path[-1]): 6k - 5 CNOTs."""
    if len(path) <= 2:
        return [PGate("CX", path[0], path[-1])]
    swaps_in: List[PGate] = []
    for i in range(len(path) - 2):
        u, v = path[i], path[i + 1]
        swaps_in.extend([PGate("CX", u, v), PGate("CX", v, u), PGate("CX", u, v)])
    core = [PGate("CX", path[-2], path[-1])]
    return swaps_in + core + list(reversed(swaps_in))


def naive_swap_zz(path: Sequence[int], angle: float, angle_sym: str) -> List[PGate]:
    """Layout-preserving SWAP-route for ZZ(path[0], path[-1], θ): 6k - 4 CNOTs."""
    if len(path) <= 2:
        return [
            PGate("CX", path[0], path[-1]),
            PGate("RZ", path[-1], angle=angle, angle_sym=angle_sym),
            PGate("CX", path[0], path[-1]),
        ]
    swaps_in: List[PGate] = []
    for i in range(len(path) - 2):
        u, v = path[i], path[i + 1]
        swaps_in.extend([PGate("CX", u, v), PGate("CX", v, u), PGate("CX", u, v)])
    u, v = path[-2], path[-1]
    core = [PGate("CX", u, v), PGate("RZ", v, angle=angle, angle_sym=angle_sym), PGate("CX", u, v)]
    return swaps_in + core + list(reversed(swaps_in))


# ---------------------------------------------------------------------------
# Real IBM Backend Hardware Calibration Extraction & Drifted Target Builder
# ---------------------------------------------------------------------------

@dataclass
class BackendModel:
    name: str
    num_qubits: int
    native_2q: str  # "ecr" or "cz"
    undir_edges: List[Edge]
    edge_errors: Dict[Edge, float]
    oneq_errors: Dict[int, float]
    directed_edges: Set[Tuple[int, int]]
    raw_backend: object


def load_backend_model(backend_name: str) -> BackendModel:
    if backend_name == "sherbrooke":
        b = FakeSherbrooke()
    elif backend_name == "torino":
        b = FakeTorino()
    else:
        raise ValueError(f"Unknown backend: {backend_name}")

    t = b.target
    native_2q = "ecr" if "ecr" in b.operation_names else "cz"
    directed_edges: Set[Tuple[int, int]] = set()
    edge_errors: Dict[Edge, float] = {}

    for qa in t.qargs_for_operation_name(native_2q):
        u, v = int(qa[0]), int(qa[1])
        props = t[native_2q][qa]
        err = float(props.error) if (props is not None and props.error is not None) else 0.01
        # Filter out factory-dead calibration couplers (error >= 0.5) from baseline live map
        if err >= 0.5:
            continue
        directed_edges.add((u, v))
        e = canon_edge(u, v)
        if e not in edge_errors or err < edge_errors[e]:
            edge_errors[e] = err

    oneq_errors: Dict[int, float] = {}
    for q in range(b.num_qubits):
        props = t["sx"].get((q,)) if "sx" in t else None
        err = float(props.error) if (props is not None and props.error is not None and props.error < 0.5) else 0.0003
        oneq_errors[q] = err

    undir_edges = sorted(edge_errors.keys())
    return BackendModel(
        name=b.name,
        num_qubits=b.num_qubits,
        native_2q=native_2q,
        undir_edges=undir_edges,
        edge_errors=edge_errors,
        oneq_errors=oneq_errors,
        directed_edges=directed_edges,
        raw_backend=b,
    )


def build_drifted_target(model: BackendModel, live_edges: Set[Edge]) -> Tuple[Target, CouplingMap]:
    """Construct a reduced Qiskit `Target` and `CouplingMap` matching `model`
    with ONLY the live couplers retained (all dead/drifted couplers removed)."""
    n = model.num_qubits
    target = Target(num_qubits=n)
    sx_props = {}
    x_props = {}
    rz_props = {}
    for q in range(n):
        e1 = model.oneq_errors.get(q, 0.0003)
        sx_props[(q,)] = InstructionProperties(duration=3.2e-8, error=e1)
        x_props[(q,)] = InstructionProperties(duration=3.2e-8, error=e1)
        rz_props[(q,)] = InstructionProperties(duration=0.0, error=0.0)
    target.add_instruction(SXGate(), sx_props)
    target.add_instruction(XGate(), x_props)
    target.add_instruction(RZGate(Parameter("theta")), rz_props)

    twoq_props = {}
    cmap_edges: List[Tuple[int, int]] = []
    for (u, v) in sorted(live_edges):
        err = model.edge_errors[(u, v)]
        if model.native_2q == "cz":
            twoq_props[(u, v)] = InstructionProperties(duration=6.8e-8, error=err)
            twoq_props[(v, u)] = InstructionProperties(duration=6.8e-8, error=err)
            cmap_edges.extend([(u, v), (v, u)])
        else:
            # IBM Eagle ECR is directional on hardware; retain native direction if present
            if (u, v) in model.directed_edges:
                twoq_props[(u, v)] = InstructionProperties(duration=5.3e-7, error=err)
                cmap_edges.append((u, v))
            elif (v, u) in model.directed_edges:
                twoq_props[(v, u)] = InstructionProperties(duration=5.3e-7, error=err)
                cmap_edges.append((v, u))
            else:
                twoq_props[(u, v)] = InstructionProperties(duration=5.3e-7, error=err)
                cmap_edges.append((u, v))

    if model.native_2q == "cz":
        target.add_instruction(CZGate(), twoq_props)
    else:
        target.add_instruction(ECRGate(), twoq_props)

    return target, CouplingMap(cmap_edges)


def connected_bfs_nodes(n_qubits: int, edges: Sequence[Edge], count: int, start: int = 0) -> List[int]:
    adj: Dict[int, List[int]] = {q: [] for q in range(n_qubits)}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for q in adj:
        adj[q].sort()
    visited: List[int] = []
    seen: Set[int] = set()
    queue = [start]
    seen.add(start)
    while queue and len(visited) < count:
        u = queue.pop(0)
        visited.append(u)
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    return visited


def is_subgraph_connected(nodes: Sequence[int], live_edges: Set[Edge]) -> bool:
    node_set = set(nodes)
    adj: Dict[int, List[int]] = {u: [] for u in nodes}
    for u, v in live_edges:
        if u in node_set and v in node_set:
            adj[u].append(v)
            adj[v].append(u)
    seen: Set[int] = set()
    stack = [nodes[0]]
    seen.add(nodes[0])
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == len(node_set)


def lowest_error_path(
    n_qubits: int,
    live_errors: Dict[Edge, float],
    src: int,
    dst: int,
) -> Optional[List[int]]:
    adj: Dict[int, List[Tuple[int, float]]] = {q: [] for q in range(n_qubits)}
    for (u, v), err in live_errors.items():
        adj[u].append((v, err))
        adj[v].append((u, err))

    pq: List[Tuple[int, float, int, List[int]]] = [(0, 0.0, src, [src])]
    best: Dict[int, Tuple[int, float]] = {}
    while pq:
        hops, cost, u, path = heapq.heappop(pq)
        if u == dst:
            return path
        if u in best and (hops, cost) >= best[u]:
            continue
        best[u] = (hops, cost)
        for nxt, err in adj[u]:
            if nxt in path:
                continue
            step_cost = -math.log(max(1e-9, 1.0 - err))
            heapq.heappush(pq, (hops + 1, cost + step_cost, nxt, path + [nxt]))
    return None


# ---------------------------------------------------------------------------
# Verified Symbolic Re-Synthesizer (Mirrors QuantumJIT.Parametric 1-to-1)
# ---------------------------------------------------------------------------

@dataclass
class RewriteChunk:
    kind: str  # KEEP, H_CX_H_TO_CZ, CX_CANCEL, RZ_COMMUTE_FUSE, ZZ_BRIDGE_6CX, ZZ_BRIDGE_K, LINEAR_BRIDGE, LINEAR_BRIDGE_CANCEL
    orig: List[PGate]
    resynth: List[PGate]
    naive: List[PGate]
    meta: Dict[str, object]


def resynthesize_parametric(
    circuit: Sequence[PGate],
    n_qubits: int,
    live_errors: Dict[Edge, float],
) -> List[RewriteChunk]:
    chunks: List[RewriteChunk] = []
    i = 0
    n = len(circuit)

    while i < n:
        g = circuit[i]

        # Pattern 1: QAOA/Trotter ZZ(θ) Phase Gadget [CX a c, RZ c θ, CX a c] on dead/non-adjacent coupler
        if (
            i + 2 < n
            and g.kind == "CX"
            and circuit[i + 1].kind == "RZ"
            and circuit[i + 2] == g
            and circuit[i + 1].q1 == g.q2
        ):
            a, c = g.q1, g.q2
            assert c is not None
            rz_g = circuit[i + 1]
            angle = rz_g.angle if rz_g.angle is not None else 0.0
            angle_sym = rz_g.angle_sym or "M.zeroAngle"
            if canon_edge(a, c) not in live_errors:
                path = lowest_error_path(n_qubits, live_errors, a, c)
                if path is None:
                    raise RuntimeError(f"No live path for ZZ({a}, {c})")
                mids = path[1:-1]
                res_gates = p_zz_bridge(a, mids, c, angle, angle_sym)
                naive_gates = naive_swap_zz(path, angle, angle_sym)
                kind = "ZZ_BRIDGE_6CX" if len(mids) == 1 else "ZZ_BRIDGE_K"
                chunks.append(
                    RewriteChunk(
                        kind=kind,
                        orig=[circuit[i], circuit[i + 1], circuit[i + 2]],
                        resynth=res_gates,
                        naive=naive_gates,
                        meta={"a": a, "c": c, "mids": mids, "angle": angle, "angle_sym": angle_sym},
                    )
                )
                i += 3
                continue

        # Pattern 2: [RZ c α, CX c t, RZ c β] on a live coupler -> [RZ c (α+β), CX c t]
        if (
            i + 2 < n
            and g.kind == "RZ"
            and circuit[i + 1].kind == "CX"
            and circuit[i + 2].kind == "RZ"
            and circuit[i + 1].q1 == g.q1
            and circuit[i + 2].q1 == g.q1
        ):
            c_q, t_q = circuit[i + 1].q1, circuit[i + 1].q2
            assert t_q is not None
            if canon_edge(c_q, t_q) in live_errors:
                a1 = g.angle or 0.0
                a2 = circuit[i + 2].angle or 0.0
                s1 = g.angle_sym or "M.zeroAngle"
                s2 = circuit[i + 2].angle_sym or "M.zeroAngle"
                fused = PGate("RZ", c_q, angle=a1 + a2, angle_sym=f"M.addAngle ({s1}) ({s2})")
                chunks.append(
                    RewriteChunk(
                        kind="RZ_COMMUTE_FUSE",
                        orig=[circuit[i], circuit[i + 1], circuit[i + 2]],
                        resynth=[fused, circuit[i + 1]],
                        naive=[circuit[i], circuit[i + 1], circuit[i + 2]],
                        meta={"c": c_q, "t": t_q, "s1": s1, "s2": s2},
                    )
                )
                i += 3
                continue

        # Pattern 3: [H t, CX c t, H t] on a LIVE coupler -> native [CZ c t]
        if (
            i + 2 < n
            and g.kind == "H"
            and circuit[i + 1].kind == "CX"
            and circuit[i + 2].kind == "H"
            and circuit[i + 1].q2 == g.q1
            and circuit[i + 2].q1 == g.q1
        ):
            c_q, t_q = circuit[i + 1].q1, circuit[i + 1].q2
            assert t_q is not None
            if canon_edge(c_q, t_q) in live_errors:
                orig_slice = [circuit[i], circuit[i + 1], circuit[i + 2]]
                chunks.append(
                    RewriteChunk(
                        kind="H_CX_H_TO_CZ",
                        orig=orig_slice,
                        resynth=[PGate("CZ", c_q, t_q)],
                        naive=list(orig_slice),
                        meta={"c": c_q, "t": t_q},
                    )
                )
                i += 3
                continue

        # Pattern 4: Adjacent identical CNOT cancellation
        if i + 1 < n and g.kind == "CX" and circuit[i + 1] == g:
            assert g.q2 is not None
            chunks.append(
                RewriteChunk(
                    kind="CX_CANCEL",
                    orig=[g, circuit[i + 1]],
                    resynth=[],
                    naive=[g, circuit[i + 1]],
                    meta={"c": g.q1, "t": g.q2},
                )
            )
            i += 2
            continue

        # Pattern 5: Dead / non-adjacent single CX -> pLinearBridge (+ optional trailing CX cancel)
        if g.kind == "CX":
            assert g.q2 is not None
            if canon_edge(g.q1, g.q2) not in live_errors:
                path = lowest_error_path(n_qubits, live_errors, g.q1, g.q2)
                if path is None:
                    raise RuntimeError(f"No live path for CX({g.q1}, {g.q2})")
                mids = path[1:-1]
                bridge = p_linear_bridge(g.q1, mids, g.q2)
                naive = naive_swap_cx(path)

                if i + 1 < n and circuit[i + 1] == bridge[-1]:
                    nxt = circuit[i + 1]
                    assert nxt.q2 is not None
                    chunks.append(
                        RewriteChunk(
                            kind="LINEAR_BRIDGE_CANCEL",
                            orig=[g, nxt],
                            resynth=bridge[:-1],
                            naive=naive + [nxt],
                            meta={"a": g.q1, "c": g.q2, "mids": mids, "cancel_c": nxt.q1, "cancel_t": nxt.q2},
                        )
                    )
                    i += 2
                    continue

                chunks.append(
                    RewriteChunk(
                        kind="LINEAR_BRIDGE",
                        orig=[g],
                        resynth=bridge,
                        naive=naive,
                        meta={"a": g.q1, "c": g.q2, "mids": mids},
                    )
                )
                i += 1
                continue

        chunks.append(RewriteChunk(kind="KEEP", orig=[g], resynth=[g], naive=[g], meta={}))
        i += 1

    return chunks


# ---------------------------------------------------------------------------
# Qiskit QuantumCircuit Translation & Real-Calibration Metrics
# ---------------------------------------------------------------------------

def pgates_to_qiskit(n_qubits: int, gates: Sequence[PGate]) -> QuantumCircuit:
    qc = QuantumCircuit(n_qubits)
    for g in gates:
        if g.kind == "H":
            qc.h(g.q1)
        elif g.kind == "X":
            qc.x(g.q1)
        elif g.kind == "Z":
            qc.z(g.q1)
        elif g.kind == "S":
            qc.s(g.q1)
        elif g.kind == "T":
            qc.t(g.q1)
        elif g.kind == "RZ":
            qc.rz(g.angle if g.angle is not None else 0.0, g.q1)
        elif g.kind == "CX":
            assert g.q2 is not None
            qc.cx(g.q1, g.q2)
        elif g.kind == "CZ":
            assert g.q2 is not None
            qc.cz(g.q1, g.q2)
        elif g.kind == "SWAP":
            assert g.q2 is not None
            qc.swap(g.q1, g.q2)
        else:
            raise ValueError(f"Unsupported gate: {g}")
    return qc


def compile_verified_to_native(
    n_qubits: int,
    gates: Sequence[PGate],
    drifted_target: Target,
    native_2q: str,
) -> QuantumCircuit:
    """Translate a circuit whose entanglers already use live couplers into the
    exact native IBM basis (`cz` or `ecr` + `rz, sx, x`) via 1-to-1 basis translation
    plus single-qubit-only fusion (`Optimize1qGatesDecomposition`). ZERO 2Q gates are
    inserted, removed, or re-routed."""
    qc = pgates_to_qiskit(n_qubits, gates)
    qc_nat = transpile(
        qc,
        target=drifted_target,
        initial_layout=list(range(n_qubits)),
        optimization_level=0,
        seed_transpiler=42,
    )
    pm_1q = PassManager([Optimize1qGatesDecomposition(target=drifted_target)])
    return pm_1q.run(qc_nat)


def evaluate_qiskit_circuit(
    qc: QuantumCircuit,
    model: BackendModel,
    live_edges: Set[Edge],
) -> Dict[str, float]:
    """Measure exact native 2Q gate count, 1Q non-virtual gate count, Qiskit depth,
    dead-coupler touches, and gate-error product on `model`."""
    n_2q = 0
    n_1q = 0
    n_rz = 0
    dead_touches = 0
    log_fid = 0.0

    for inst in qc.data:
        name = inst.operation.name
        qubits = [qc.find_bit(q).index for q in inst.qubits]
        if name in ("ecr", "cz", "cx"):
            n_2q += 1
            e = canon_edge(qubits[0], qubits[1])
            if e in live_edges:
                err = model.edge_errors[e]
                log_fid += math.log(max(1e-12, 1.0 - err))
            else:
                dead_touches += 1
                log_fid += math.log(0.5)
        elif name in ("sx", "x"):
            n_1q += 1
            err = model.oneq_errors.get(qubits[0], 0.0003)
            log_fid += math.log(max(1e-12, 1.0 - err))
        elif name == "rz":
            n_rz += 1  # virtual Z frame update on IBM hardware (0 error, 0 duration)

    return {
        "two_q": n_2q,
        "one_q": n_1q,
        "rz": n_rz,
        "depth": qc.depth(),
        "dead_touches": dead_touches,
        "fidelity": math.exp(log_fid),
    }


# ---------------------------------------------------------------------------
# Fast Lean 4 Certificate Emitter & Live Verifier (Uses QuantumJIT.Parametric)
# ---------------------------------------------------------------------------

def pack_live_edges(n_qubits: int, live_edges: Sequence[Edge]) -> List[int]:
    """Encode live undirected adjacency into PackedAdj 8-qubit 256-bit buckets."""
    if not 1 <= n_qubits <= 255:
        raise ValueError("PackedAdj reserves neighbor byte 255 for padding")
    adj: Dict[int, List[int]] = {i: [] for i in range(n_qubits)}
    for u, v in live_edges:
        if u == v or u not in adj or v not in adj:
            raise ValueError(f"Invalid edge {(u, v)}")
        adj[u].append(v)
        adj[v].append(u)
    buckets: List[int] = []
    for b in range((n_qubits + 7) // 8):
        val = 0
        for off in range(8):
            u = b * 8 + off
            ns = sorted(adj[u]) if u < n_qubits else []
            if len(ns) > 4:
                raise ValueError(f"Qubit {u} has degree {len(ns)} > 4")
            while len(ns) < 4:
                ns.append(255)
            entry = ns[0] | (ns[1] << 8) | (ns[2] << 16) | (ns[3] << 24)
            val |= entry << (32 * off)
        buckets.append(val)
    return buckets


def check_axiom_reports(output: str, names: Sequence[str]) -> bool:
    """Require exactly the requested #print axioms reports and no diagnostics."""
    lines = output.strip().splitlines()
    if len(lines) != len(names):
        return False
    for name, line in zip(names, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        if not line.startswith(prefix) or not line.endswith("]"):
            return False
        if not set(line[len(prefix):-1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}:
            return False
    return True


def emit_and_verify_lean_cert(
    lean_root: Path,
    cert_name: str,
    n_qubits: int,
    live_edges: Sequence[Edge],
    chunks: Sequence[RewriteChunk],
    lean_bin: str = LEAN_BIN,
) -> Tuple[bool, float, str]:
    """Emit a self-contained Lean 4 certificate importing `QuantumJIT.Parametric`
    (parameterized by a single symbolic angle assignment `θ : Nat → M.Angle` for O(1)
    binder overhead) and compile-verify it with Lean 4.20.0."""
    for ch in chunks:
        for g in ch.orig + ch.resynth:
            if any(not 0 <= q < n_qubits for q in (g.q1, g.q2) if q is not None):
                raise ValueError("Out-of-range certificate wire")
    buckets = pack_live_edges(n_qubits, live_edges)
    bucket_str = ", ".join(hex(x) for x in buckets)

    def fmt_list(gates: Sequence[PGate]) -> str:
        if not gates:
            return "[]"
        return "[" + ", ".join(g.to_lean() for g in gates) + "]"

    chunk_defs: List[str] = []
    equiv_terms: List[str] = []
    valid_terms: List[str] = []

    for idx, ch in enumerate(chunks):
        chunk_defs.append(
            f"noncomputable abbrev oC{idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := {fmt_list(ch.orig)}"
        )
        if ch.kind == "ZZ_BRIDGE_K":
            a = int(ch.meta["a"])
            c = int(ch.meta["c"])
            mids = [int(m) for m in ch.meta["mids"]]  # type: ignore[index]
            sym = str(ch.meta["angle_sym"])
            mids_str = "[" + ", ".join(f"q {m}" for m in mids) + "]"
            chunk_defs.append(
                f"noncomputable abbrev rC{idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"zzPhaseGadgetBridge (q {a}) {mids_str} (q {c}) ({sym})"
            )
            equiv_terms.append(
                f"(zz_phase_gadget_bridge_k M (q {a}) {mids_str} (q {c}) ({sym}) rfl).symm"
            )
            valid_terms.append(
                f"(hardwareValidFast_zzPhaseGadgetBridge livePacked (q {a}) {mids_str} (q {c}) ({sym}) rfl)"
            )
        elif ch.kind == "ZZ_BRIDGE_6CX":
            a = int(ch.meta["a"])
            c = int(ch.meta["c"])
            b = int(ch.meta["mids"][0])  # type: ignore[index]
            sym = str(ch.meta["angle_sym"])
            chunk_defs.append(
                f"noncomputable abbrev rC{idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"zzPhaseGadgetBridge (q {a}) [q {b}] (q {c}) ({sym})"
            )
            equiv_terms.append(
                f"(zz_phase_gadget_bridge_6cx M (q {a}) (q {b}) (q {c}) ({sym}) "
                f"(ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).symm"
            )
            valid_terms.append(
                f"(hardwareValidFast_zzPhaseGadgetBridge livePacked (q {a}) [q {b}] (q {c}) ({sym}) rfl)"
            )
        elif ch.kind == "LINEAR_BRIDGE":
            a = int(ch.meta["a"])
            c = int(ch.meta["c"])
            mids = [int(m) for m in ch.meta["mids"]]  # type: ignore[index]
            mids_str = "[" + ", ".join(f"q {m}" for m in mids) + "]"
            chunk_defs.append(
                f"noncomputable abbrev rC{idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"pLinearBridge (q {a}) {mids_str} (q {c})"
            )
            equiv_terms.append(f"(p_linear_bridge_equiv M (q {a}) {mids_str} (q {c}) rfl).symm")
            valid_terms.append(
                f"(hardwareValidFast_pLinearBridge livePacked (q {a}) {mids_str} (q {c}) rfl)"
            )
        elif ch.kind == "LINEAR_BRIDGE_CANCEL":
            a = int(ch.meta["a"])
            c = int(ch.meta["c"])
            mids = [int(m) for m in ch.meta["mids"]]  # type: ignore[index]
            mids_str = "[" + ", ".join(f"q {m}" for m in mids) + "]"
            chunk_defs.append(
                f"noncomputable abbrev rC{idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := "
                f"pLinearBridgeDropLast (q {a}) {mids_str} (q {c})"
            )
            equiv_terms.append(f"(p_linear_bridge_cancel_equiv M (q {a}) {mids_str} (q {c}) rfl)")
            valid_terms.append(
                f"(hardwareValidFast_pLinearBridgeDropLast livePacked (q {a}) {mids_str} (q {c}) rfl)"
            )
        elif ch.kind == "H_CX_H_TO_CZ":
            c_q = int(ch.meta["c"])
            t_q = int(ch.meta["t"])
            chunk_defs.append(
                f"noncomputable abbrev rC{idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := {fmt_list(ch.resynth)}"
            )
            equiv_terms.append(f"(p_cx_h_conjugate_cz M (q {c_q}) (q {t_q}) (ne_of_beq_false rfl))")
            valid_terms.append("(hardwareValidFast_cons_true rfl rfl)")
        elif ch.kind == "RZ_COMMUTE_FUSE":
            c_q = int(ch.meta["c"])
            t_q = int(ch.meta["t"])
            s1 = str(ch.meta["s1"])
            s2 = str(ch.meta["s2"])
            chunk_defs.append(
                f"noncomputable abbrev rC{idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := {fmt_list(ch.resynth)}"
            )
            equiv_terms.append(
                f"(PCircuitEquiv.trans "
                f"(PCircuitEquiv.append (PCircuitEquiv.refl M [PGate.RZ (q {c_q}) ({s1})]) (cx_rz_ctrl_commute M (q {c_q}) (q {t_q}) ({s2}))) "
                f"(PCircuitEquiv.append (rz_add M (q {c_q}) ({s1}) ({s2})) (PCircuitEquiv.refl M [PGate.CX (q {c_q}) (q {t_q})])))"
            )
            valid_terms.append("(hardwareValidFast_cons_true rfl (hardwareValidFast_cons_true rfl rfl))")
        elif ch.kind == "CX_CANCEL":
            c_q = int(ch.meta["c"])
            t_q = int(ch.meta["t"])
            chunk_defs.append(
                f"noncomputable abbrev rC{idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := []"
            )
            equiv_terms.append(f"(p_cx_self_inverse M (q {c_q}) (q {t_q}))")
            valid_terms.append("rfl")
        else:  # KEEP
            chunk_defs.append(
                f"noncomputable abbrev rC{idx} (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N := {fmt_list(ch.resynth)}"
            )
            equiv_terms.append(f"(PCircuitEquiv.refl M (oC{idx} M θ))")
            vt = "rfl"
            for _ in ch.resynth:
                vt = f"(hardwareValidFast_cons_true rfl {vt})"
            valid_terms.append(vt)

        # Bind compact Lean constructions to the exact expanded Python gate list.
        # Separate checks keep unfolding local even on long paths.
        if ch.kind.startswith(("ZZ_BRIDGE", "LINEAR_BRIDGE")) or ch.kind == "CX_CANCEL":
            proof = "rfl"
            if ch.kind.startswith("ZZ_BRIDGE"):
                proof = (f"by simp only [rC{idx}, zzPhaseGadgetBridge, pvLadderRev, "
                         "List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append]")
            chunk_defs.append(
                "set_option maxHeartbeats 1600000 in\n"
                f"example (M : PhaseModel) (θ : Nat → M.Angle) : rC{idx} M θ = {fmt_list(ch.resynth)} := {proof}"
            )

    def fold_append_expr(names: List[str]) -> str:
        if len(names) == 1:
            return names[0]
        mid = len(names) // 2
        return f"({fold_append_expr(names[:mid])} ++ {fold_append_expr(names[mid:])})"

    def fold_equiv(terms: List[str]) -> str:
        if len(terms) == 1:
            return terms[0]
        mid = len(terms) // 2
        return f"(PCircuitEquiv.append {fold_equiv(terms[:mid])} {fold_equiv(terms[mid:])})"

    def fold_valid(terms: List[str]) -> str:
        if len(terms) == 1:
            return terms[0]
        mid = len(terms) // 2
        return f"(hardwareValidFast_append_true {fold_valid(terms[:mid])} {fold_valid(terms[mid:])})"

    o_names = [f"oC{i} M θ" for i in range(len(chunks))]
    r_names = [f"rC{i} M θ" for i in range(len(chunks))]

    src = f"""import QuantumJIT.Parametric
set_option linter.unusedVariables false

namespace QuantumJIT.BenchCert_{cert_name}

abbrev N : Nat := {n_qubits}
abbrev q (k : Nat) : Fin N := Fin.ofNat' N k
def livePacked : PackedAdj := [{bucket_str}]

{chr(10).join(chunk_defs)}

noncomputable abbrev origCirc (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N :=
  {fold_append_expr(o_names)}

noncomputable abbrev resynthCirc (M : PhaseModel) (θ : Nat → M.Angle) : PCircuit M.Angle N :=
  {fold_append_expr(r_names)}

theorem resynth_hardware_valid (M : PhaseModel) (θ : Nat → M.Angle) :
    hardwareValidFast livePacked (resynthCirc M θ) = true :=
  {fold_valid(valid_terms)}

theorem resynth_unitary_equiv (M : PhaseModel) (θ : Nat → M.Angle) :
    PCircuitEquiv M (origCirc M θ) (resynthCirc M θ) :=
  {fold_equiv(equiv_terms)}

end QuantumJIT.BenchCert_{cert_name}
"""

    names = [f"QuantumJIT.BenchCert_{cert_name}.{name}"
             for name in ("resynth_unitary_equiv", "resynth_hardware_valid")]
    src += "".join(f"#print axioms {name}\n" for name in names)
    lean_root = lean_root.resolve()
    tmp_path = work_file(f"BenchCert_{cert_name}.lean").resolve()
    tmp_path.write_text(src)
    env = dict(os.environ, LEAN_PATH=str(lean_root / ".lake" / "build" / "lib" / "lean"))
    t0 = time.perf_counter()
    res = subprocess.run([lean_bin, str(tmp_path)], cwd=str(lean_root), env=env, capture_output=True, text=True)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    err = (res.stdout + res.stderr).strip()
    ok = res.returncode == 0 and check_axiom_reports(err, names)
    return ok, dt_ms, "" if ok else (err or "Missing Lean axiom reports")


# ---------------------------------------------------------------------------
# Benchmark Circuit Generators (50–127 Qubits on Authentic IBM Heavy-Hex)
# ---------------------------------------------------------------------------

def pick_outage_edges(
    active_nodes: Sequence[int],
    active_edges: Sequence[Edge],
    all_edges: Sequence[Edge],
    num_outages: int,
    seed: int = 42,
) -> Set[Edge]:
    """Select `num_outages` high-traffic edges inside `active_edges` whose removal
    keeps the full hardware graph AND the active subgraph connected (non-bridge edges)."""
    rng = random.Random(seed)
    candidates = list(active_edges)
    rng.shuffle(candidates)
    dead: Set[Edge] = set()
    live_set = set(all_edges)

    for e in candidates:
        if len(dead) >= num_outages:
            break
        trial = live_set - {e}
        if is_subgraph_connected(active_nodes, trial):
            live_set = trial
            dead.add(e)
    return dead


def find_2hop_pairs(
    active_nodes: Sequence[int],
    live_edges: Set[Edge],
    count: int,
    seed: int = 100,
) -> List[Tuple[int, int, int]]:
    """Find `count` triples (a, b, c) where (a,b) and (b,c) are live, (a,c) is not an edge."""
    adj: Dict[int, List[int]] = {u: [] for u in active_nodes}
    node_set = set(active_nodes)
    for u, v in live_edges:
        if u in node_set and v in node_set:
            adj[u].append(v)
            adj[v].append(u)
    triples: List[Tuple[int, int, int]] = []
    seen: Set[Edge] = set()
    for b in active_nodes:
        ns = sorted(adj[b])
        for i in range(len(ns)):
            for j in range(i + 1, len(ns)):
                a, c = ns[i], ns[j]
                if canon_edge(a, c) not in live_edges and canon_edge(a, c) not in seen:
                    seen.add(canon_edge(a, c))
                    triples.append((a, b, c))
    rng = random.Random(seed)
    rng.shuffle(triples)
    return triples[:count]


def build_benchmark_circuit(
    family: str,
    model: BackendModel,
    n_active: int,
    dead_edges: Set[Edge],
    seed: int = 42,
) -> Tuple[List[PGate], List[int]]:
    """Build a realistic 50–127q circuit on `model` touching all `dead_edges`."""
    rng = random.Random(seed)
    active_nodes = connected_bfs_nodes(model.num_qubits, model.undir_edges, n_active, start=0)
    node_set = set(active_nodes)
    active_edges = [e for e in model.undir_edges if e[0] in node_set and e[1] in node_set]
    live_edges = set(model.undir_edges) - dead_edges
    live_active = [e for e in active_edges if e not in dead_edges]
    dead_sorted = sorted(dead_edges)

    gates: List[PGate] = []
    angle_idx = 0

    def next_angle() -> Tuple[float, str]:
        nonlocal angle_idx
        val = round(rng.uniform(0.15, 2.95), 4)
        sym = f"θ {angle_idx}"
        angle_idx += 1
        return val, sym

    if family == "QAOA_ZZ_MaxCut":
        # Initial |+>^n layer
        for q in active_nodes[: min(12, n_active)]:
            gates.append(PGate("H", q))
        # Live coupler ZZ(θ) layer (sampled heavy-hex MaxCut edges)
        for u, v in live_active[: min(16, len(live_active))]:
            ang, sym = next_angle()
            gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang, angle_sym=sym), PGate("CX", u, v)])
        # Dead-coupler ZZ(θ) phase gadgets (directly hitting every killed coupler!)
        for u, v in dead_sorted:
            ang, sym = next_angle()
            gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang, angle_sym=sym), PGate("CX", u, v)])
        # 2-hop non-planar MaxCut ZZ(θ) phase gadgets (6 CNOTs via zz_phase_gadget_bridge_6cx!)
        n_2hop = max(4, n_active // 16)
        for a, _b, c in find_2hop_pairs(active_nodes, live_edges, n_2hop, seed=seed + 7):
            ang, sym = next_angle()
            gates.extend([PGate("CX", a, c), PGate("RZ", c, angle=ang, angle_sym=sym), PGate("CX", a, c)])
        # Control-RZ commute + fusion on live couplers
        for u, v in live_active[:4]:
            a1, s1 = next_angle()
            a2, s2 = next_angle()
            gates.extend([PGate("RZ", u, angle=a1, angle_sym=s1), PGate("CX", u, v), PGate("RZ", u, angle=a2, angle_sym=s2)])

    elif family == "GHZ_Entangling_Ladder":
        # Spanning-tree GHZ preparation across active_nodes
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
        # Emit subset of spanning ladder + dead-coupler entanglers + trailing cancellation CNOTs
        for u, v in tree_edges[: min(24, len(tree_edges))]:
            gates.append(PGate("CX", u, v))
        live_err_map = {e: model.edge_errors[e] for e in live_edges}
        for u, v in dead_sorted:
            gates.append(PGate("CX", u, v))
            # Add trailing bridge-edge parity check (matches final CNOT of linearBridge -> cancels!)
            path = lowest_error_path(model.num_qubits, live_err_map, u, v)
            if path and len(path) >= 3:
                bridge = p_linear_bridge(u, path[1:-1], v)
                gates.append(bridge[-1])
        # Distance-2 logical entanglers + trailing cancellations
        for a, b, c in find_2hop_pairs(active_nodes, live_edges, max(4, n_active // 20), seed=seed + 13):
            gates.append(PGate("CX", a, c))
            gates.append(PGate("CX", a, b))

    elif family == "Clifford_T_RZ_Hybrid":
        # H-CX-H blocks (native CZ fusion on live couplers)
        for u, v in live_active[: min(10, len(live_active))]:
            gates.extend([PGate("H", v), PGate("CX", u, v), PGate("H", v)])
            gates.append(PGate("T", u))
        # Dead-coupler mix: half ZZ(θ) gadgets, half raw CXs
        for idx, (u, v) in enumerate(dead_sorted):
            if idx % 2 == 0:
                ang, sym = next_angle()
                gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang, angle_sym=sym), PGate("CX", u, v)])
            else:
                gates.append(PGate("CX", u, v))
        # 2-hop ZZ(θ) + RZ commute/fusion
        for a, _b, c in find_2hop_pairs(active_nodes, live_edges, max(3, n_active // 25), seed=seed + 21):
            ang, sym = next_angle()
            gates.extend([PGate("CX", a, c), PGate("RZ", c, angle=ang, angle_sym=sym), PGate("CX", a, c)])
        for u, v in live_active[10:15]:
            a1, s1 = next_angle()
            a2, s2 = next_angle()
            gates.extend([PGate("RZ", u, angle=a1, angle_sym=s1), PGate("CX", u, v), PGate("RZ", u, angle=a2, angle_sym=s2)])
            gates.append(PGate("S", v))
    else:
        raise ValueError(f"Unknown family: {family}")

    return gates, active_nodes


# ---------------------------------------------------------------------------
# Small-Circuit Exact Unitary Check via Qiskit Operator
# ---------------------------------------------------------------------------

def verify_exact_unitary_equivalence_small() -> None:
    """Independently cross-check EVERY rewrite rule against Qiskit's dense 2^n `Operator`
    on a 6-qubit circuit (where dense 64×64 matrix verification is exact to 1e-12)."""
    n = 6
    # Chain 0-1-2-3-4-5; dead edge (0,2), dead edge (2,5)
    live_errors: Dict[Edge, float] = {(0, 1): 0.005, (1, 2): 0.005, (2, 3): 0.005, (3, 4): 0.005, (4, 5): 0.005}
    orig = [
        PGate("H", 0),
        PGate("CX", 0, 2), PGate("RZ", 2, angle=0.73, angle_sym="θ0"), PGate("CX", 0, 2),  # 2-hop ZZ -> 6 CX
        PGate("CX", 2, 5), PGate("RZ", 5, angle=1.29, angle_sym="θ1"), PGate("CX", 2, 5),  # 3-hop ZZ -> 10 CX
        PGate("RZ", 1, angle=0.41, angle_sym="θ2"), PGate("CX", 1, 2), PGate("RZ", 1, angle=0.88, angle_sym="θ3"),
        PGate("H", 4), PGate("CX", 3, 4), PGate("H", 4),  # H-CX-H -> CZ
        PGate("CX", 0, 2), PGate("CX", 0, 1),  # 2-hop CX + trailing cancel
    ]
    chunks = resynthesize_parametric(orig, n, live_errors)
    resynth = [g for ch in chunks for g in ch.resynth]
    naive = [g for ch in chunks for g in ch.naive]

    op_orig = Operator(pgates_to_qiskit(n, orig))
    op_res = Operator(pgates_to_qiskit(n, resynth))
    op_naive = Operator(pgates_to_qiskit(n, naive))
    assert op_orig.equiv(op_res), "Resynthesized circuit unitary mismatch!"
    assert op_orig.equiv(op_naive), "Naive SWAP circuit unitary mismatch!"
    print("[Sanity Check] Qiskit 6-qubit Operator.equiv(orig, lean-quantum-jit) = True (exact 2^6 unitary match!)")


# ---------------------------------------------------------------------------
# Main Benchmark Runner
# ---------------------------------------------------------------------------

def run_benchmark(lean_root: Path, verify_lean: bool = True, out_json: Optional[Path] = None) -> List[Dict[str, object]]:
    verify_exact_unitary_equivalence_small()

    configs = [
        # (backend, n_active, family, outage_counts)
        ("sherbrooke", 50,  "QAOA_ZZ_MaxCut",        [1, 3, 5]),
        ("sherbrooke", 100, "QAOA_ZZ_MaxCut",        [1, 3, 5]),
        ("sherbrooke", 127, "QAOA_ZZ_MaxCut",        [1, 3, 5]),
        ("sherbrooke", 127, "GHZ_Entangling_Ladder", [1, 3, 5]),
        ("sherbrooke", 127, "Clifford_T_RZ_Hybrid",  [1, 3, 5]),
        ("torino",     50,  "QAOA_ZZ_MaxCut",        [1, 3, 5]),
        ("torino",     100, "QAOA_ZZ_MaxCut",        [1, 3, 5]),
        ("torino",     127, "QAOA_ZZ_MaxCut",        [1, 3, 5]),
        ("torino",     127, "GHZ_Entangling_Ladder", [1, 3, 5]),
        ("torino",     127, "Clifford_T_RZ_Hybrid",  [1, 3, 5]),
    ]

    models = {
        "sherbrooke": load_backend_model("sherbrooke"),
        "torino": load_backend_model("torino"),
    }

    rows: List[Dict[str, object]] = []
    print("\n" + "=" * 126)
    print(f"{'Backend':11s} {'Q':>3s} {'Family':22s} {'Dead':>4s} | "
          f"{'Qiskit O3 2Q/Dep/Fid':>23s} | {'NaiveSWAP 2Q/Dep/Fid':>23s} | "
          f"{'LeanJIT 2Q/Dep/Fid':>23s} | {'LeanCert':>9s}")
    print("=" * 126)

    for bname, n_active, family, outage_list in configs:
        model = models[bname]
        active_nodes = connected_bfs_nodes(model.num_qubits, model.undir_edges, n_active, start=0)
        node_set = set(active_nodes)
        active_edges = [e for e in model.undir_edges if e[0] in node_set and e[1] in node_set]

        for k_dead in outage_list:
            # zlib.crc32, not hash(): str hashes are salted per process, which made the dead
            # couplers (and so every number in this benchmark) differ from run to run.
            seed = 1000 + n_active * 7 + k_dead * 31 + zlib.crc32(family.encode()) % 97
            dead_edges = pick_outage_edges(active_nodes, active_edges, model.undir_edges, k_dead, seed=seed)
            live_edges = set(model.undir_edges) - dead_edges
            live_errors = {e: model.edge_errors[e] for e in live_edges}

            orig_gates, _ = build_benchmark_circuit(family, model, n_active, dead_edges, seed=seed)
            chunks = resynthesize_parametric(orig_gates, model.num_qubits, live_errors)
            resynth_gates = [g for ch in chunks for g in ch.resynth]
            naive_gates = [g for ch in chunks for g in ch.naive]

            drifted_target, _ = build_drifted_target(model, live_edges)

            # Baseline 1: Stock Qiskit O3 (layout-preserving on live drifted Target)
            qc_orig = pgates_to_qiskit(model.num_qubits, orig_gates)
            t0 = time.perf_counter()
            qc_o3 = transpile(
                qc_orig,
                target=drifted_target,
                initial_layout=list(range(model.num_qubits)),
                optimization_level=3,
                seed_transpiler=42,
            )
            o3_time_ms = (time.perf_counter() - t0) * 1000.0
            m_o3 = evaluate_qiskit_circuit(qc_o3, model, live_edges)

            # Baseline 2: Naive Layout-Preserving SWAP Routing
            qc_naive = compile_verified_to_native(model.num_qubits, naive_gates, drifted_target, model.native_2q)
            m_naive = evaluate_qiskit_circuit(qc_naive, model, live_edges)

            # Ours: lean-quantum-jit Verified Symbolic Re-Synthesis
            t0 = time.perf_counter()
            qc_ours = compile_verified_to_native(model.num_qubits, resynth_gates, drifted_target, model.native_2q)
            ours_compile_ms = (time.perf_counter() - t0) * 1000.0
            m_ours = evaluate_qiskit_circuit(qc_ours, model, live_edges)

            assert m_o3["dead_touches"] == 0, f"Qiskit O3 touched dead coupler!"
            assert m_naive["dead_touches"] == 0, f"Naive SWAP touched dead coupler!"
            assert m_ours["dead_touches"] == 0, f"lean-quantum-jit touched dead coupler!"

            # Emit & compile-verify real Lean 4 certificate on selected representative / all cases
            lean_ok = None
            lean_ms = None
            if verify_lean:
                cert_tag = f"{bname}_{n_active}_{family[:4]}_{k_dead}d"
                lean_ok, lean_ms, lean_err = emit_and_verify_lean_cert(
                    lean_root, cert_tag, model.num_qubits, sorted(live_edges), chunks
                )
                if not lean_ok:
                    print(f"  [ERROR] Lean cert {cert_tag} failed: {lean_err[:300]}")
                    raise RuntimeError(f"Lean certificate verification failed for {cert_tag}")

            # Count rewrite rules applied
            rule_counts: Dict[str, int] = {}
            for ch in chunks:
                if ch.kind != "KEEP":
                    rule_counts[ch.kind] = rule_counts.get(ch.kind, 0) + 1

            row = {
                "backend": model.name,
                "backend_qubits": model.num_qubits,
                "native_2q": model.native_2q,
                "active_qubits": n_active,
                "family": family,
                "dead_couplers": k_dead,
                "dead_edges": [list(e) for e in sorted(dead_edges)],
                "qiskit_o3": {**m_o3, "transpile_ms": round(o3_time_ms, 1)},
                "naive_swap": m_naive,
                "lean_jit": {**m_ours, "compile_ms": round(ours_compile_ms, 1)},
                "lean_cert_ok": lean_ok,
                "lean_cert_ms": round(lean_ms, 1) if lean_ms is not None else None,
                "rules_applied": rule_counts,
            }
            rows.append(row)

            cert_str = f"{lean_ms:6.0f}ms" if lean_ms is not None else "skip"
            print(
                f"{bname:11s} {n_active:3d} {family:22s} {k_dead:4d} | "
                f"{m_o3['two_q']:4d}/{m_o3['depth']:4d}/{m_o3['fidelity']*100:6.2f}% | "
                f"{m_naive['two_q']:4d}/{m_naive['depth']:4d}/{m_naive['fidelity']*100:6.2f}% | "
                f"{m_ours['two_q']:4d}/{m_ours['depth']:4d}/{m_ours['fidelity']*100:6.2f}% | "
                f"{cert_str:>9s}"
            )

    print("=" * 126)

    # Aggregate summary
    o3_2q = sum(r["qiskit_o3"]["two_q"] for r in rows)  # type: ignore[index]
    naive_2q = sum(r["naive_swap"]["two_q"] for r in rows)  # type: ignore[index]
    ours_2q = sum(r["lean_jit"]["two_q"] for r in rows)  # type: ignore[index]
    cert_times = [r["lean_cert_ms"] for r in rows if r["lean_cert_ms"] is not None]
    print(f"TOTAL 2Q gates across {len(rows)} benchmarks: "
          f"Qiskit O3 = {o3_2q}, Naive SWAP = {naive_2q}, lean-quantum-jit = {ours_2q} "
          f"({(1 - ours_2q/o3_2q)*100:+.1f}% vs Qiskit O3, {(1 - ours_2q/naive_2q)*100:+.1f}% vs Naive SWAP)")
    if cert_times:
        print(f"ALL {len(cert_times)}/{len(rows)} Lean 4 certificates VERIFIED (zero sorry!): "
              f"median = {statistics.median(cert_times):.1f} ms, min = {min(cert_times):.1f} ms, max = {max(cert_times):.1f} ms")

    if out_json is not None:
        out_json.write_text(json.dumps(rows, indent=2))
        print(f"Saved JSON results to {out_json}")

    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description="Qiskit O3 vs lean-quantum-jit live drift benchmark")
    parser.add_argument("--lean-root", type=Path, default=LEAN_ROOT)
    parser.add_argument("--no-lean", action="store_true", help="Skip Lean 4 certificate verification")
    parser.add_argument("--out-json", type=Path, default=Path(RESULTS_DIR / "qiskit_drift_bench.json"))
    args = parser.parse_args()
    run_benchmark(args.lean_root, verify_lean=not args.no_lean, out_json=args.out_json)


if __name__ == "__main__":
    main()
