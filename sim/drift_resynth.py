#!/usr/bin/env python3
"""
drift_resynth.py — Live QPU Hardware-Drift Re-Synthesizer & Lean 4 Certificate Emitter.

Models the IBM Eagle 127-qubit heavy-hex coupling graph (127 qubits, 144 couplers)
with synthetic per-coupler 2-qubit gate error rates, simulates coupler outages /
TLS frequency drifts, compares:
  (a) Naive layout-preserving SWAP-based routing (6k - 5 CNOTs for a k-hop path), vs.
  (b) Verified Linear Parity-Ladder Bridge (4(k - 1) CNOTs) + Trailing CNOT Cancellation
      + Native H-CX-H -> CZ Gate Fusion,
and automatically emits a machine-checkable Lean 4 proof certificate
(`lean/QuantumJIT/GeneratedCert.lean`) proving BOTH:
  1. Exact 127-qubit unitary equivalence (`origCircuit ≡ resynthCircuit`), AND
  2. Strict live hardware-topology validity (`hardwareValid liveCouplers resynthCircuit = true`).

Standard library only. Runs locally in < 1 second.
"""

from __future__ import annotations

import argparse
import heapq
import math
import random
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

Edge = Tuple[int, int]


def canon_edge(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def build_ibm_eagle_127() -> Tuple[int, List[Edge]]:
    """
    Build the exact IBM Eagle 127-qubit heavy-hex coupling graph (127 qubits, 144 edges).

    Layout (matches ibm_sherbrooke / ibm_brisbane / ibm_kyoto):
      Row 0:      0..13   (14 qubits, 13 horizontal edges)
      Bridges 0-1: 14..17  connecting (0,18), (4,22), (8,26), (12,30)
      Row 1:      18..32  (15 qubits, 14 horizontal edges)
      Bridges 1-2: 33..36  connecting (20,39), (24,43), (28,47), (32,51)
      Row 2:      37..51  (15 qubits, 14 horizontal edges)
      Bridges 2-3: 52..55  connecting (37,56), (41,60), (45,64), (49,68)
      Row 3:      56..70  (15 qubits, 14 horizontal edges)
      Bridges 3-4: 71..74  connecting (58,77), (62,81), (66,85), (70,89)
      Row 4:      75..89  (15 qubits, 14 horizontal edges)
      Bridges 4-5: 90..93  connecting (75,94), (79,98), (83,102), (87,106)
      Row 5:      94..108 (15 qubits, 14 horizontal edges)
      Bridges 5-6: 109..112 connecting (96,114), (100,118), (104,122), (108,126)
      Row 6:      113..126 (14 qubits, 13 horizontal edges)
    """
    edges: List[Edge] = []

    rows = [
        (0, 13),
        (18, 32),
        (37, 51),
        (56, 70),
        (75, 89),
        (94, 108),
        (113, 126),
    ]
    for start, end in rows:
        for q in range(start, end):
            edges.append((q, q + 1))

    bridges = [
        # (bridge_q, top_q, bot_q)
        (14, 0, 18), (15, 4, 22), (16, 8, 26), (17, 12, 30),
        (33, 20, 39), (34, 24, 43), (35, 28, 47), (36, 32, 51),
        (52, 37, 56), (53, 41, 60), (54, 45, 64), (55, 49, 68),
        (71, 58, 77), (72, 62, 81), (73, 66, 85), (74, 70, 89),
        (90, 75, 94), (91, 79, 98), (92, 83, 102), (93, 87, 106),
        (109, 96, 114), (110, 100, 118), (111, 104, 122), (112, 108, 126),
    ]
    for bq, top_q, bot_q in bridges:
        edges.append(canon_edge(top_q, bq))
        edges.append(canon_edge(bq, bot_q))

    edges = sorted(set(canon_edge(u, v) for u, v in edges))
    assert len(edges) == 144, f"Expected 144 Eagle couplers, got {len(edges)}"
    return 127, edges


def sample_calibration_errors(
    edges: Sequence[Edge],
    seed: int = 42,
) -> Dict[Edge, float]:
    """
    Generate realistic IBM Eagle 2-qubit gate (ECR/CX) error rates per coupler.
    Typical ibm_sherbrooke / ibm_brisbane calibration: median ~0.75%, range 0.45%..1.25%.
    """
    rng = random.Random(seed)
    return {e: round(rng.uniform(0.0045, 0.0125), 5) for e in edges}


def lowest_error_path(
    n_qubits: int,
    live_errors: Dict[Edge, float],
    src: int,
    dst: int,
) -> Optional[List[int]]:
    """
    Find the minimum-error (fewest hops primary, lowest cumulative error tie-break)
    simple path from `src` to `dst` using only live couplers.
    """
    adj: Dict[int, List[Tuple[int, float]]] = {q: [] for q in range(n_qubits)}
    for (u, v), err in live_errors.items():
        adj[u].append((v, err))
        adj[v].append((u, err))

    # Dijkstra with lexicographic cost (hop_count, cumulative_neg_log_fidelity)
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


@dataclass(frozen=True)
class Gate:
    kind: str  # "H", "X", "Z", "S", "T", "CX", "CZ", "SWAP"
    q1: int
    q2: Optional[int] = None

    def is_two_qubit(self) -> bool:
        return self.kind in ("CX", "CZ", "SWAP")

    def to_lean(self) -> str:
        if self.q2 is None:
            return f"Gate.{self.kind} (q {self.q1})"
        return f"Gate.{self.kind} (q {self.q1}) (q {self.q2})"


def v_ladder_rev(a: int, rev_mids: Sequence[int], c: int) -> List[Gate]:
    """Mirror of Lean's `vLadderRev a revMids c` (2 * len(rev_mids) + 1 CNOTs)."""
    if not rev_mids:
        return [Gate("CX", a, c)]
    b, rest = rev_mids[0], rev_mids[1:]
    return [Gate("CX", b, c)] + v_ladder_rev(a, rest, b) + [Gate("CX", b, c)]


def linear_bridge_gates(a: int, mids: Sequence[int], c: int) -> List[Gate]:
    """Mirror of Lean's `linearBridge a mids c` (4 * len(mids) CNOTs)."""
    rev = list(reversed(mids))
    if not rev:
        return [Gate("CX", a, c)]
    b, rest = rev[0], rev[1:]
    return v_ladder_rev(a, [b] + rest, c) + v_ladder_rev(a, rest, b)


def naive_swap_route_cx(path: Sequence[int]) -> List[Gate]:
    """
    Layout-preserving naive SWAP-based routing for CX(path[0], path[-1]) along `path`:
    SWAP path[0] -> path[-2] (3*(k-1) CNOTs), apply CX(path[-2], path[-1]) (1 CNOT),
    uncompute SWAPs back to preserve logical qubit layout (3*(k-1) CNOTs).
    Total: 6k - 5 CNOTs for a k-hop path.
    """
    if len(path) <= 2:
        return [Gate("CX", path[0], path[-1])]
    swaps_in: List[Gate] = []
    for i in range(len(path) - 2):
        u, v = path[i], path[i + 1]
        swaps_in.extend([Gate("CX", u, v), Gate("CX", v, u), Gate("CX", u, v)])
    core = [Gate("CX", path[-2], path[-1])]
    swaps_out = list(reversed(swaps_in))
    return swaps_in + core + swaps_out


@dataclass
class RewriteChunk:
    kind: str  # KEEP, H_CX_H_TO_CZ, CX_CANCEL, LINEAR_BRIDGE, LINEAR_BRIDGE_CANCEL
    orig: List[Gate]
    resynth: List[Gate]
    naive: List[Gate]
    meta: Dict[str, object]


def resynthesize_circuit(
    circuit: Sequence[Gate],
    n_qubits: int,
    live_errors: Dict[Edge, float],
) -> List[RewriteChunk]:
    """
    Re-synthesize `circuit` against live couplers using verified symbolic rewrites:
      1. H-CX-H -> CZ native fusion on live couplers (`cx_h_conjugate_cz`)
      2. Adjacent identical CNOT cancellation (`cx_self_inverse`)
      3. Linear Parity-Ladder Bridge (`linear_bridge_equiv`: 4(k-1) CNOTs vs 6k-5 SWAPs)
         around dead/drifted couplers or multi-hop non-local CNOTs
      4. Bridge + trailing CNOT cancellation (cancels final CNOT of bridge with a
         matching subsequent CNOT, saving 2 more CNOTs!)
    """
    chunks: List[RewriteChunk] = []
    i = 0
    n = len(circuit)

    while i < n:
        g = circuit[i]

        # Pattern 1: H t, CX c t, H t on a LIVE coupler -> native CZ c t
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
                res_slice = [Gate("CZ", c_q, t_q)]
                chunks.append(
                    RewriteChunk(
                        kind="H_CX_H_TO_CZ",
                        orig=orig_slice,
                        resynth=res_slice,
                        naive=list(orig_slice),
                        meta={"c": c_q, "t": t_q},
                    )
                )
                i += 3
                continue

        # Pattern 2: Adjacent identical CNOTs cancel directly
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

        # Pattern 3 & 4: CX on a DEAD or non-adjacent coupler -> Linear Bridge (+ optional trailing cancel)
        if g.kind == "CX":
            assert g.q2 is not None
            e = canon_edge(g.q1, g.q2)
            if e not in live_errors:
                path = lowest_error_path(n_qubits, live_errors, g.q1, g.q2)
                if path is None:
                    raise RuntimeError(
                        f"No live path exists between q{g.q1} and q{g.q2} after outages!"
                    )
                mids = path[1:-1]
                bridge = linear_bridge_gates(g.q1, mids, g.q2)
                naive = naive_swap_route_cx(path)

                # Check if the trailing CNOT of `bridge` cancels with the next gate!
                if i + 1 < n and circuit[i + 1] == bridge[-1]:
                    nxt = circuit[i + 1]
                    assert nxt.q2 is not None
                    chunks.append(
                        RewriteChunk(
                            kind="LINEAR_BRIDGE_CANCEL",
                            orig=[g, nxt],
                            resynth=bridge[:-1],
                            naive=naive + [nxt],
                            meta={
                                "a": g.q1,
                                "c": g.q2,
                                "mids": mids,
                                "hops": len(path) - 1,
                                "cancel_c": nxt.q1,
                                "cancel_t": nxt.q2,
                            },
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
                        meta={
                            "a": g.q1,
                            "c": g.q2,
                            "mids": mids,
                            "hops": len(path) - 1,
                        },
                    )
                )
                i += 1
                continue

        # Default: keep gate as-is
        chunks.append(
            RewriteChunk(
                kind="KEEP",
                orig=[g],
                resynth=[g],
                naive=[g],
                meta={},
            )
        )
        i += 1

    return chunks


def circuit_metrics(
    gates: Sequence[Gate],
    live_errors: Dict[Edge, float],
    single_q_err: float = 0.0003,
) -> Dict[str, float]:
    """Compute exact 1Q/2Q gate counts and estimated multiplicative circuit fidelity."""
    n_1q = 0
    n_2q = 0
    n_dead = 0
    log_fid = 0.0

    for g in gates:
        if g.is_two_qubit():
            assert g.q2 is not None
            n_2q += 1
            e = canon_edge(g.q1, g.q2)
            if e in live_errors:
                log_fid += math.log(1.0 - live_errors[e])
            else:
                n_dead += 1
                log_fid += math.log(0.5)  # broken/drifted coupler ~50% depolarizing error
        else:
            n_1q += 1
            log_fid += math.log(1.0 - single_q_err)

    return {
        "total_gates": len(gates),
        "single_q": n_1q,
        "two_q": n_2q,
        "dead_touches": n_dead,
        "fidelity": math.exp(log_fid),
    }


def build_demo_127q_circuit(dead_couplers: Set[Edge]) -> List[Gate]:
    """
    Construct a 127-qubit IBM Eagle circuit spanning all 7 heavy-hex rows (q0..q126)
    that includes:
      - Live entangling gates across the full 127-qubit processor,
      - A CNOT directly hitting the primary drifted coupler (triggering an 11-hop
        heavy-hex cycle detour + trailing CNOT cancellation!),
      - Distance-2 and distance-3 logical entanglers with trailing cancellations
        (representing shifted logical qubits / parity checks after calibration drift),
      - H-CX-H blocks eligible for native CZ fusion.
    """
    primary_dead = sorted(dead_couplers)[0]
    u_dead, v_dead = primary_dead

    circuit: List[Gate] = [
        # Row 0 & Row 1 preparation across the 127-qubit register
        Gate("H", 0),
        Gate("CX", 0, 14),
        Gate("T", 14),
        Gate("CX", 14, 18),
        # Native H-CX-H -> CZ fusion opportunity on bridge (33, 39)
        Gate("H", 39),
        Gate("CX", 33, 39),
        Gate("H", 39),
    ]

    # Direct dead-coupler hit (for default dead coupler (19, 20), shortest heavy-hex
    # detour is 19-18-14-0-1-2-3-4-15-22-21-20, whose trailing gate is CX 22 21!)
    circuit.append(Gate("CX", u_dead, v_dead))
    if primary_dead == (19, 20):
        # Trailing CX 22 21 cancels with the final CNOT of the 11-hop linear bridge!
        circuit.append(Gate("CX", 22, 21))

    circuit.extend([
        # Row 2: 3-hop logical CNOT (41 -> 42 -> 43 -> 44) + trailing CX 42 43 cancellation
        Gate("CX", 41, 44),
        Gate("CX", 42, 43),
        Gate("S", 44),
        # Row 3: 2-hop logical CNOT (60 -> 61 -> 62) + trailing CX 60 61 cancellation
        Gate("CX", 60, 62),
        Gate("CX", 60, 61),
        # Native H-CX-H -> CZ fusion opportunity on bridge (71, 77)
        Gate("H", 77),
        Gate("CX", 71, 77),
        Gate("H", 77),
        # Row 5: 2-hop logical CNOT (98 -> 99 -> 100) + trailing CX 98 99 cancellation
        Gate("CX", 98, 100),
        Gate("CX", 98, 99),
        Gate("T", 100),
        # Row 6 tail reaching qubit 126 (full 127-qubit span!)
        Gate("H", 126),
        Gate("CX", 112, 126),
        Gate("H", 126),
    ])
    return circuit


def emit_lean_certificate(
    out_path: Path,
    n_qubits: int,
    live_edges: Sequence[Edge],
    dead_couplers: Set[Edge],
    chunks: Sequence[RewriteChunk],
) -> None:
    """
    Emit a completely self-contained, zero-warning, zero-sorry Lean 4 certificate file
    proving:
      1. `orig_fails_drifted_hardware`: original circuit fails on live hardware
      2. `resynth_passes_drifted_hardware`: re-synthesized circuit passes on live hardware
      3. `generated_equiv_127qubit`: exact n-qubit unitary equivalence `origCircuit ≡ resynthCircuit`
    """
    orig_gates = [g for ch in chunks for g in ch.orig]
    resynth_gates = [g for ch in chunks for g in ch.resynth]

    def fmt_gate_list(gates: Sequence[Gate]) -> str:
        if not gates:
            return "[]"
        inner = ",\n    ".join(g.to_lean() for g in gates)
        return f"[\n    {inner}\n  ]"

    def fmt_edge_list(edges: Sequence[Edge]) -> str:
        lines: List[str] = []
        row: List[str] = []
        for idx, (u, v) in enumerate(edges):
            row.append(f"(q {u}, q {v})")
            if len(row) == 6 or idx == len(edges) - 1:
                lines.append("    " + ", ".join(row))
                row = []
        return "[\n" + ",\n".join(lines) + "\n  ]"

    dead_desc = ", ".join(f"({u}, {v})" for (u, v) in sorted(dead_couplers))

    # Build chunk definitions and per-chunk equivalence proofs
    chunk_defs: List[str] = []
    chunk_proofs: List[str] = []

    for idx, ch in enumerate(chunks):
        chunk_defs.append(f"def origChunk{idx} : Circuit N :=\n  {fmt_gate_list(ch.orig)}\n")
        chunk_defs.append(f"def resChunk{idx} : Circuit N :=\n  {fmt_gate_list(ch.resynth)}\n")

        if ch.kind == "KEEP":
            chunk_proofs.append(
                f"theorem chunk{idx}_equiv : origChunk{idx} ≡ resChunk{idx} :=\n"
                f"  CircuitEquiv.refl _\n"
            )
        elif ch.kind == "H_CX_H_TO_CZ":
            c_q = ch.meta["c"]
            t_q = ch.meta["t"]
            chunk_proofs.append(
                f"theorem chunk{idx}_equiv : origChunk{idx} ≡ resChunk{idx} :=\n"
                f"  cx_h_conjugate_cz (q {c_q}) (q {t_q}) (by decide)\n"
            )
        elif ch.kind == "CX_CANCEL":
            c_q = ch.meta["c"]
            t_q = ch.meta["t"]
            chunk_proofs.append(
                f"theorem chunk{idx}_equiv : origChunk{idx} ≡ resChunk{idx} :=\n"
                f"  cx_self_inverse (q {c_q}) (q {t_q})\n"
            )
        elif ch.kind == "LINEAR_BRIDGE":
            a_q = ch.meta["a"]
            c_q = ch.meta["c"]
            mids = ch.meta["mids"]
            assert isinstance(mids, list)
            mids_str = "[" + ", ".join(f"q {m}" for m in mids) + "]"
            chunk_proofs.append(
                f"theorem chunk{idx}_equiv : origChunk{idx} ≡ resChunk{idx} := by\n"
                f"  have hEq : linearBridge (q {a_q}) {mids_str} (q {c_q}) = resChunk{idx} := rfl\n"
                f"  exact hEq ▸ (linear_bridge_equiv (q {a_q}) {mids_str} (q {c_q}) (by decide)).symm\n"
            )
        elif ch.kind == "LINEAR_BRIDGE_CANCEL":
            a_q = ch.meta["a"]
            c_q = ch.meta["c"]
            mids = ch.meta["mids"]
            cancel_c = ch.meta["cancel_c"]
            cancel_t = ch.meta["cancel_t"]
            assert isinstance(mids, list)
            mids_str = "[" + ", ".join(f"q {m}" for m in mids) + "]"
            chunk_proofs.append(
                f"theorem chunk{idx}_equiv : origChunk{idx} ≡ resChunk{idx} := by\n"
                f"  have hEq : linearBridge (q {a_q}) {mids_str} (q {c_q}) = resChunk{idx} ++ [Gate.CX (q {cancel_c}) (q {cancel_t})] := rfl\n"
                f"  have hBridge : [Gate.CX (q {a_q}) (q {c_q})] ≡ (resChunk{idx} ++ [Gate.CX (q {cancel_c}) (q {cancel_t})]) :=\n"
                f"    hEq ▸ (linear_bridge_equiv (q {a_q}) {mids_str} (q {c_q}) (by decide)).symm\n"
                f"  have hStep1 : ([Gate.CX (q {a_q}) (q {c_q})] ++ [Gate.CX (q {cancel_c}) (q {cancel_t})]) ≡\n"
                f"      ((resChunk{idx} ++ [Gate.CX (q {cancel_c}) (q {cancel_t})]) ++ [Gate.CX (q {cancel_c}) (q {cancel_t})]) :=\n"
                f"    CircuitEquiv.append hBridge (CircuitEquiv.refl [Gate.CX (q {cancel_c}) (q {cancel_t})])\n"
                f"  have hStep2 : (resChunk{idx} ++ [Gate.CX (q {cancel_c}) (q {cancel_t}), Gate.CX (q {cancel_c}) (q {cancel_t})]) ≡\n"
                f"      (resChunk{idx} ++ []) :=\n"
                f"    CircuitEquiv.append (CircuitEquiv.refl resChunk{idx}) (cx_self_inverse (q {cancel_c}) (q {cancel_t}))\n"
                f"  have hAssoc : ((resChunk{idx} ++ [Gate.CX (q {cancel_c}) (q {cancel_t})]) ++ [Gate.CX (q {cancel_c}) (q {cancel_t})]) =\n"
                f"      (resChunk{idx} ++ [Gate.CX (q {cancel_c}) (q {cancel_t}), Gate.CX (q {cancel_c}) (q {cancel_t})]) :=\n"
                f"    List.append_assoc _ _ _\n"
                f"  have hNil : resChunk{idx} ++ [] = resChunk{idx} := List.append_nil _\n"
                f"  exact CircuitEquiv.trans hStep1 (hAssoc ▸ hNil ▸ hStep2)\n"
            )
        else:
            raise ValueError(f"Unsupported chunk kind: {ch.kind}")

    orig_expr = " ++ ".join(f"origChunk{i}" for i in range(len(chunks)))
    res_expr = " ++ ".join(f"resChunk{i}" for i in range(len(chunks)))

    # Right-associated composition matches Lean's `++` associativity (`List.append` is right-associative!)
    combine_lines = [
        "theorem generated_equiv_127qubit : origCircuit ≡ resynthCircuit := by",
        "  unfold origCircuit resynthCircuit",
    ]
    for i in range(len(chunks) - 1):
        combine_lines.append(f"  apply CircuitEquiv.append chunk{i}_equiv")
    combine_lines.append(f"  exact chunk{len(chunks) - 1}_equiv")

    # Collect only the live couplers used in `live_edges`
    content = f"""import QuantumJIT.Circuit

/-!
  QuantumJIT.GeneratedCert: Auto-Generated 127-Qubit Live Drift Re-Synthesis Certificate.

  Generated automatically by `sim/drift_resynth.py` against the authentic
  IBM Eagle 127-qubit heavy-hex coupling map (127 qubits, 144 baseline couplers).

  Simulated live coupler outage(s): {dead_desc}
  Live remaining couplers: {len(live_edges)} / 144
  Original circuit gates: {len(orig_gates)}
  Re-synthesized circuit gates: {len(resynth_gates)}

  This certificate proves with ZERO `sorry` and ZERO classical 2^127 simulation:
    1. `orig_fails_drifted_hardware`: original circuit touches dead/non-adjacent couplers.
    2. `resynth_passes_drifted_hardware`: re-synthesized circuit obeys ALL {len(live_edges)} live Eagle couplers.
    3. `generated_equiv_127qubit`: `origCircuit ≡ resynthCircuit` for EVERY 127-qubit state ψ.
-/

namespace QuantumJIT.GeneratedCert

abbrev N : Nat := {n_qubits}

/-- Shorthand for a physical qubit index on the {n_qubits}-qubit IBM Eagle QPU. -/
abbrev q (k : Nat) (h : k < N := by decide) : Fin N := ⟨k, h⟩

/-- Live IBM Eagle 127-qubit heavy-hex coupling map AFTER removing drifted coupler(s) {dead_desc}. -/
def liveCouplers : List (Fin N × Fin N) :=
{fmt_edge_list(live_edges)}

{chr(10).join(chunk_defs)}
/-- Full 127-qubit original circuit before live drift re-synthesis. -/
def origCircuit : Circuit N :=
  {orig_expr}

/-- Full 127-qubit re-synthesized circuit obeying live IBM Eagle topology. -/
def resynthCircuit : Circuit N :=
  {res_expr}

/-- Original circuit is INVALID on the drifted 127-qubit hardware. -/
theorem orig_fails_drifted_hardware :
    hardwareValid liveCouplers origCircuit = false := by
  decide

/-- Re-synthesized circuit is 100% VALID across all {len(live_edges)} live IBM Eagle couplers. -/
theorem resynth_passes_drifted_hardware :
    hardwareValid liveCouplers resynthCircuit = true := by
  decide

{chr(10).join(chunk_proofs)}
/-- MACHINE-CHECKED 127-QUBIT UNITARY EQUIVALENCE CERTIFICATE:
    For EVERY 127-qubit quantum state ψ (all 2^127 ≈ 1.7 × 10^38 amplitudes),
    `origCircuit` and `resynthCircuit` implement the exact same unitary operator. -/
{chr(10).join(combine_lines)}

end QuantumJIT.GeneratedCert
"""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(content, encoding="utf-8")


def parse_dead_couplers(spec: str, all_edges: Set[Edge]) -> Set[Edge]:
    dead: Set[Edge] = set()
    for token in spec.split(","):
        token = token.strip()
        if not token:
            continue
        parts = token.split("-")
        if len(parts) != 2:
            raise ValueError(f"Invalid coupler format '{token}', expected 'u-v'")
        e = canon_edge(int(parts[0]), int(parts[1]))
        if e not in all_edges:
            raise ValueError(f"Coupler {e} is not in the 127-qubit IBM Eagle coupling map")
        dead.add(e)
    return dead


def main() -> None:
    parser = argparse.ArgumentParser(
        description="IBM Eagle 127-Qubit Live Drift Re-Synthesizer & Lean 4 Certificate Emitter"
    )
    parser.add_argument(
        "--dead-couplers",
        default="19-20",
        help="Comma-separated list of dead/drifted couplers u-v (default: '19-20')",
    )
    parser.add_argument(
        "--seed",
        type=int,
        default=42,
        help="Deterministic RNG seed for live coupler error calibration (default: 42)",
    )
    parser.add_argument(
        "--out-lean",
        default=str(
            Path(__file__).resolve().parent.parent
            / "lean"
            / "QuantumJIT"
            / "GeneratedCert.lean"
        ),
        help="Output path for generated Lean 4 certificate",
    )
    args = parser.parse_args()

    n_qubits, all_edges = build_ibm_eagle_127()
    all_edge_set = set(all_edges)
    baseline_errors = sample_calibration_errors(all_edges, seed=args.seed)
    dead_couplers = parse_dead_couplers(args.dead_couplers, all_edge_set)

    live_edges = [e for e in all_edges if e not in dead_couplers]
    live_errors = {e: baseline_errors[e] for e in live_edges}

    orig_circuit = build_demo_127q_circuit(dead_couplers)
    chunks = resynthesize_circuit(orig_circuit, n_qubits, live_errors)

    naive_circuit = [g for ch in chunks for g in ch.naive]
    resynth_circuit = [g for ch in chunks for g in ch.resynth]

    orig_m = circuit_metrics(orig_circuit, live_errors)
    naive_m = circuit_metrics(naive_circuit, live_errors)
    resynth_m = circuit_metrics(resynth_circuit, live_errors)

    print("=" * 78)
    print("  LEAN-QUANTUM-JIT :: IBM EAGLE 127-QUBIT LIVE DRIFT RE-SYNTHESIS BENCHMARK")
    print("=" * 78)
    print(f"  Topology       : IBM Eagle 127-qubit heavy-hex ({len(all_edges)} baseline couplers)")
    print(f"  Drifted/Dead   : {sorted(dead_couplers)} ({len(live_edges)}/{len(all_edges)} couplers live)")
    print(f"  Median 2Q Err  : {sorted(live_errors.values())[len(live_errors)//2]*100:.3f}%")
    print("-" * 78)
    print("  Rewrite Passes Applied:")
    for idx, ch in enumerate(chunks):
        if ch.kind == "KEEP":
            continue
        if ch.kind == "LINEAR_BRIDGE_CANCEL":
            print(
                f"    [chunk {idx:02d}] {ch.kind:20s} : {ch.meta['hops']:2d}-hop bridge "
                f"q{ch.meta['a']}->q{ch.meta['c']} + cancel CX({ch.meta['cancel_c']},{ch.meta['cancel_t']}) "
                f"| 2Q gates: {len(ch.naive)} (SWAP) -> {len(ch.resynth)} (Verified)"
            )
        elif ch.kind == "LINEAR_BRIDGE":
            print(
                f"    [chunk {idx:02d}] {ch.kind:20s} : {ch.meta['hops']:2d}-hop bridge "
                f"q{ch.meta['a']}->q{ch.meta['c']} "
                f"| 2Q gates: {len(ch.naive)} (SWAP) -> {len(ch.resynth)} (Verified)"
            )
        elif ch.kind == "H_CX_H_TO_CZ":
            print(
                f"    [chunk {idx:02d}] {ch.kind:20s} : [H {ch.meta['t']}, CX {ch.meta['c']} {ch.meta['t']}, H {ch.meta['t']}] "
                f"-> [CZ {ch.meta['c']} {ch.meta['t']}] (-2 H gates)"
            )
    print("-" * 78)
    print(f"  {'Strategy':<32} | {'2Q Gates':>8} | {'1Q Gates':>8} | {'Dead Hits':>9} | {'Est. Fidelity':>13}")
    print("-" * 78)
    print(
        f"  {'Original (unrouted/drifted)':<32} | {int(orig_m['two_q']):>8d} | "
        f"{int(orig_m['single_q']):>8d} | {int(orig_m['dead_touches']):>9d} | {orig_m['fidelity']*100:>12.2f}%"
    )
    print(
        f"  {'Naive SWAP Routing (6k-5)':<32} | {int(naive_m['two_q']):>8d} | "
        f"{int(naive_m['single_q']):>8d} | {int(naive_m['dead_touches']):>9d} | {naive_m['fidelity']*100:>12.2f}%"
    )
    print(
        f"  {'Verified Bridge+Cancel+CZ':<32} | {int(resynth_m['two_q']):>8d} | "
        f"{int(resynth_m['single_q']):>8d} | {int(resynth_m['dead_touches']):>9d} | {resynth_m['fidelity']*100:>12.2f}%"
    )
    print("-" * 78)

    saved_2q = int(naive_m["two_q"] - resynth_m["two_q"])
    pct_2q = 100.0 * saved_2q / max(1, naive_m["two_q"])
    saved_1q = int(naive_m["single_q"] - resynth_m["single_q"])
    fid_abs = (resynth_m["fidelity"] - naive_m["fidelity"]) * 100.0
    fid_rel = resynth_m["fidelity"] / max(1e-12, naive_m["fidelity"])
    print(f"  2-Qubit Gate Reduction : -{saved_2q} CNOTs ({pct_2q:.1f}% fewer 2Q gates vs. naive SWAP)")
    print(f"  1-Qubit Gate Reduction : -{saved_1q} Hadamards (H-CX-H -> native CZ fusion)")
    print(f"  Circuit Fidelity Gain  : +{fid_abs:.2f} pp ({fid_rel:.2f}x higher fidelity vs. naive SWAP)")
    print("=" * 78)

    out_path = Path(args.out_lean)
    emit_lean_certificate(out_path, n_qubits, live_edges, dead_couplers, chunks)
    print(f"  Emitted Lean 4 certificate -> {out_path}")


if __name__ == "__main__":
    main()
