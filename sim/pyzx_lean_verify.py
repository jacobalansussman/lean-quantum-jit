#!/usr/bin/env python3
"""
pyzx_lean_verify.py -- a Clifford+T peephole pass with whole-circuit Lean certificates,
compared with PyZX.

The pass (`optimize_with_lean_proof`) does adjacent-gate cancellation, commutation and
CX-phase-CX gadget merging on gate lists.  It does not use ZX diagrams, despite the "zx" in
several identifiers.  For each of 13 synthetic circuits (50-200 qubit registers) it emits a
`CircuitEquiv` certificate, which Lean checks by reflection against a helper file
("ZXEngine") that this script generates and builds.  Only Lean's standard axioms are accepted.

PyZX baselines (unverified): `basic_optimization`, `full_optimize` (120 s limit) and
`full_reduce` + `extract_circuit`, each on every circuit.  The summary's `like_for_like`
block compares each PyZX pipeline with this pass on the circuits that pipeline completed.

Scope: the 13 circuits are structured phase-gadget circuits generated in this file. On PyZX's
random `CNOT_HAD_PHASE_circuit` generator, the pass removes fewer T gates than
`basic_optimization` (see sim/zx_neutral_check.py).

Output: results/pyzx_lean_results.json (about 15 minutes).
"""

from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import os
import random
import statistics
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import pyzx as zx
from qiskit import QuantumCircuit
from qiskit.quantum_info import Operator
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401


# ---------------------------------------------------------------------------
# Gate IR (1-to-1 with lean/QuantumJIT/Circuit.lean)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CGate:
    kind: str  # "X", "Z", "S", "T", "H", "CX", "CZ"
    q1: int
    q2: Optional[int] = None

    def is_two_qubit(self) -> bool:
        return self.kind in ("CX", "CZ")

    def is_diag(self) -> bool:
        return self.kind in ("Z", "S", "T", "CZ")

    def to_lean(self) -> str:
        if self.q2 is None:
            return f"Gate.{self.kind} (q {self.q1})"
        return f"Gate.{self.kind} (q {self.q1}) (q {self.q2})"


def diag_indep(g: CGate, q: int) -> bool:
    if g.kind in ("Z", "S", "T"):
        return g.q1 != q
    if g.kind == "CZ":
        return g.q1 != q and g.q2 != q
    return False


def can_commute(g1: CGate, g2: CGate) -> bool:
    """Exact mirror of Lean's `ZXEngine.canCommute`."""
    if g1.is_diag() and g2.is_diag():
        return True
    if g1.is_diag():
        if g2.kind in ("X", "H"):
            return diag_indep(g1, g2.q1)
        if g2.kind == "CX":
            assert g2.q2 is not None
            return diag_indep(g1, g2.q2)
        return False
    if g2.is_diag():
        if g1.kind in ("X", "H"):
            return diag_indep(g2, g1.q1)
        if g1.kind == "CX":
            assert g1.q2 is not None
            return diag_indep(g2, g1.q2)
        return False
    # Both non-diagonal (X, H, CX)
    k1, k2 = g1.kind, g2.kind
    if k1 == "X" and k2 == "X":
        return True
    if k1 == "X" and k2 == "H":
        return g1.q1 != g2.q1
    if k1 == "H" and k2 == "X":
        return g1.q1 != g2.q1
    if k1 == "X" and k2 == "CX":
        return g1.q1 != g2.q1
    if k1 == "CX" and k2 == "X":
        return g2.q1 != g1.q1
    if k1 == "H" and k2 == "H":
        return g1.q1 != g2.q1
    if k1 == "H" and k2 == "CX":
        return g1.q1 != g2.q1 and g1.q1 != g2.q2
    if k1 == "CX" and k2 == "H":
        return g2.q1 != g1.q1 and g2.q1 != g1.q2
    if k1 == "CX" and k2 == "CX":
        return g1.q1 != g2.q2 and g2.q1 != g1.q2
    return False


def is_self_inv_pair(g1: CGate, g2: CGate) -> bool:
    return g1 == g2 and g1.kind in ("X", "Z", "H", "CX", "CZ")


def match_zz_at(circ: Sequence[CGate], i: int) -> Optional[Tuple[int, int, str]]:
    """Match [CX a b, P b, CX a b] (P in {T, S, Z}, a != b) at index i."""
    if i + 2 >= len(circ):
        return None
    g0, g1, g2 = circ[i], circ[i + 1], circ[i + 2]
    if (
        g0.kind == "CX"
        and g2 == g0
        and g0.q2 is not None
        and g0.q1 != g0.q2
        and g1.kind in ("T", "S", "Z")
        and g1.q1 == g0.q2
    ):
        return (g0.q1, g0.q2, g1.kind)
    return None


def circuit_stats(circ: Sequence[CGate]) -> Dict[str, int]:
    total = len(circ)
    two_q = sum(1 for g in circ if g.is_two_qubit())
    t_cnt = sum(1 for g in circ if g.kind == "T")
    one_q = total - two_q
    return {"total_gates": total, "two_q": two_q, "t_count": t_cnt, "one_q": one_q}


# ---------------------------------------------------------------------------
# PyZX & Qiskit Conversion Helpers
# ---------------------------------------------------------------------------

def cgates_to_pyzx(n_qubits: int, circ: Sequence[CGate]) -> zx.Circuit:
    c = zx.Circuit(n_qubits)
    for g in circ:
        if g.kind == "H":
            c.add_gate("HAD", g.q1)
        elif g.kind == "X":
            c.add_gate("NOT", g.q1)
        elif g.kind == "Z":
            c.add_gate("Z", g.q1)
        elif g.kind == "S":
            c.add_gate("S", g.q1)
        elif g.kind == "T":
            c.add_gate("T", g.q1)
        elif g.kind == "CX":
            assert g.q2 is not None
            c.add_gate("CNOT", g.q1, g.q2)
        elif g.kind == "CZ":
            assert g.q2 is not None
            c.add_gate("CZ", g.q1, g.q2)
        else:
            raise ValueError(f"Unsupported gate: {g}")
    return c


def pyzx_stats(c: zx.Circuit) -> Dict[str, int]:
    basic = c.to_basic_gates()
    total = len(basic.gates)
    two_q = basic.twoqubitcount()
    t_cnt = basic.tcount()
    return {
        "total_gates": total,
        "two_q": two_q,
        "t_count": t_cnt,
        "one_q": total - two_q,
    }


def cgates_to_qiskit(n_qubits: int, circ: Sequence[CGate]) -> QuantumCircuit:
    qc = QuantumCircuit(n_qubits)
    for g in circ:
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
        elif g.kind == "CX":
            assert g.q2 is not None
            qc.cx(g.q1, g.q2)
        elif g.kind == "CZ":
            assert g.q2 is not None
            qc.cz(g.q1, g.q2)
    return qc


# ---------------------------------------------------------------------------
# Proof-Producing Verified ZX/Algebraic Pass Engine
# ---------------------------------------------------------------------------

def compress_ops(ops: Sequence[str]) -> List[str]:
    """Merge consecutive `EditOp.keep k` entries into a single `EditOp.keep (k1+k2)`."""
    out: List[str] = []
    acc_keep = 0
    for op in ops:
        if op.startswith("KEEP:"):
            acc_keep += int(op.split(":")[1])
        else:
            if acc_keep > 0:
                out.append(f"EditOp.keep {acc_keep}")
                acc_keep = 0
            out.append(op)
    if acc_keep > 0:
        out.append(f"EditOp.keep {acc_keep}")
    return out


def run_pass_canonical_zz(circ: List[CGate]) -> Tuple[List[CGate], Optional[List[str]]]:
    """Flip any ZZ(P) gadget [CX a b, P b, CX a b] with a > b to [CX b a, P a, CX b a]."""
    out: List[CGate] = []
    ops: List[str] = []
    changed = False
    i = 0
    n = len(circ)
    while i < n:
        m = match_zz_at(circ, i)
        if m is not None and m[0] > m[1]:
            a, b, p = m
            out.extend([CGate("CX", b, a), CGate(p, a), CGate("CX", b, a)])
            ops.append("EditOp.zzFlip")
            changed = True
            i += 3
        else:
            out.append(circ[i])
            ops.append("KEEP:1")
            i += 1
    return out, (compress_ops(ops) if changed else None)


def run_pass_local_reduce(circ: List[CGate], rule_counts: Dict[str, int]) -> Tuple[List[CGate], Optional[List[str]]]:
    """Single left-to-right pass applying non-overlapping local reductions:
    zzMergeTT, zzMergeSS, zzSToCz, zzZToZZ, hCxHToCz, cancel2, fuseTT, fuseSS."""
    out: List[CGate] = []
    ops: List[str] = []
    changed = False
    i = 0
    n = len(circ)
    while i < n:
        # 1. Adjacent ZZ gadget merges (ZZ(T)+ZZ(T)->ZZ(S), ZZ(S)+ZZ(S)->ZZ(Z))
        m1 = match_zz_at(circ, i)
        if m1 is not None:
            m2 = match_zz_at(circ, i + 3)
            if m2 is not None and m1[0] == m2[0] and m1[1] == m2[1] and m1[2] == m2[2]:
                a, b, p = m1
                if p == "T":
                    out.extend([CGate("CX", a, b), CGate("S", b), CGate("CX", a, b)])
                    ops.append("EditOp.zzMergeTT")
                    rule_counts["zzMergeTT"] = rule_counts.get("zzMergeTT", 0) + 1
                    changed = True
                    i += 6
                    continue
                if p == "S":
                    out.extend([CGate("CX", a, b), CGate("Z", b), CGate("CX", a, b)])
                    ops.append("EditOp.zzMergeSS")
                    rule_counts["zzMergeSS"] = rule_counts.get("zzMergeSS", 0) + 1
                    changed = True
                    i += 6
                    continue
            # Extract ZZ(Z) -> [Z a, Z b] immediately (eliminates 2 CNOTs!)
            if m1[2] == "Z":
                a, b, _ = m1
                out.extend([CGate("Z", a), CGate("Z", b)])
                ops.append("EditOp.zzZToZZ")
                rule_counts["zzZToZZ"] = rule_counts.get("zzZToZZ", 0) + 1
                changed = True
                i += 3
                continue
            # Extract ZZ(S) -> [S a, S b, CZ a b] (2 CNOTs -> 1 CZ!)
            if m1[2] == "S":
                a, b, _ = m1
                out.extend([CGate("S", a), CGate("S", b), CGate("CZ", a, b)])
                ops.append("EditOp.zzSToCz")
                rule_counts["zzSToCz"] = rule_counts.get("zzSToCz", 0) + 1
                changed = True
                i += 3
                continue

        # 2. H-CX-H -> CZ
        if (
            i + 2 < n
            and circ[i].kind == "H"
            and circ[i + 1].kind == "CX"
            and circ[i + 2].kind == "H"
            and circ[i + 1].q2 == circ[i].q1
            and circ[i + 2].q1 == circ[i].q1
            and circ[i + 1].q1 != circ[i + 1].q2
        ):
            c_q, t_q = circ[i + 1].q1, circ[i + 1].q2
            assert t_q is not None
            out.append(CGate("CZ", c_q, t_q))
            ops.append("EditOp.hCxHToCz")
            rule_counts["hCxHToCz"] = rule_counts.get("hCxHToCz", 0) + 1
            changed = True
            i += 3
            continue

        # 3. Adjacent 2-gate cancellations & phase fusions
        if i + 1 < n:
            g1, g2 = circ[i], circ[i + 1]
            if is_self_inv_pair(g1, g2):
                ops.append("EditOp.cancel2")
                k = f"cancel_{g1.kind}"
                rule_counts[k] = rule_counts.get(k, 0) + 1
                changed = True
                i += 2
                continue
            if g1.kind == "T" and g2.kind == "T" and g1.q1 == g2.q1:
                out.append(CGate("S", g1.q1))
                ops.append("EditOp.fuseTT")
                rule_counts["fuseTT"] = rule_counts.get("fuseTT", 0) + 1
                changed = True
                i += 2
                continue
            if g1.kind == "S" and g2.kind == "S" and g1.q1 == g2.q1:
                out.append(CGate("Z", g1.q1))
                ops.append("EditOp.fuseSS")
                rule_counts["fuseSS"] = rule_counts.get("fuseSS", 0) + 1
                changed = True
                i += 2
                continue

        out.append(circ[i])
        ops.append("KEEP:1")
        i += 1
    return out, (compress_ops(ops) if changed else None)


def zphase_rank(p: str) -> int:
    return 0 if p == "T" else (1 if p == "S" else 2)


def diag_rank(g: CGate) -> Tuple[int, int, int]:
    if g.kind == "T":
        return (0, g.q1, 0)
    if g.kind == "S":
        return (1, g.q1, 0)
    if g.kind == "Z":
        return (2, g.q1, 0)
    if g.kind == "CZ":
        assert g.q2 is not None
        return (3, g.q1, g.q2)
    return (4, 0, 0)


def insert_zz_py(item: Tuple[int, int, str], lst: List[Tuple[int, int, str]]) -> List[Tuple[int, int, str]]:
    a, b, p = item
    k1 = (a, b, zphase_rank(p))
    out: List[Tuple[int, int, str]] = []
    inserted = False
    for x in lst:
        k2 = (x[0], x[1], zphase_rank(x[2]))
        if not inserted and k1 <= k2:
            out.append(item)
            inserted = True
        out.append(x)
    if not inserted:
        out.append(item)
    return out


def insert_diag_py(g: CGate, lst: List[CGate]) -> List[CGate]:
    k1 = diag_rank(g)
    out: List[CGate] = []
    inserted = False
    for x in lst:
        if not inserted and k1 <= diag_rank(x):
            out.append(g)
            inserted = True
        out.append(x)
    if not inserted:
        out.append(g)
    return out


def run_pass_zz_sort_blocks(circ: List[CGate], rule_counts: Dict[str, int]) -> Tuple[List[CGate], Optional[List[str]]]:
    """Single O(L) pass emitting `EditOp.zzSortBlock k` on every maximal contiguous block
    of >= 2 tokens (ZZ gadgets and/or diagonal gates T/S/Z/CZ) that is not already sorted!
    Replaces dozens of bubble-sort sweeps with ONE verified pass."""
    out: List[CGate] = []
    ops: List[str] = []
    changed = False
    i = 0
    n = len(circ)
    while i < n:
        # Greedily parse maximal contiguous block of ZZ gadgets + diagonal gates
        j = i
        k_tokens = 0
        zzs: List[Tuple[int, int, str]] = []
        diags: List[CGate] = []
        orig_block: List[CGate] = []
        while j < n:
            m = match_zz_at(circ, j)
            if m is not None:
                zzs = insert_zz_py(m, zzs)
                orig_block.extend(circ[j : j + 3])
                k_tokens += 1
                j += 3
            elif circ[j].is_diag():
                diags = insert_diag_py(circ[j], diags)
                orig_block.append(circ[j])
                k_tokens += 1
                j += 1
            else:
                break

        if k_tokens >= 2:
            sorted_block: List[CGate] = []
            for a, b, p in zzs:
                sorted_block.extend([CGate("CX", a, b), CGate(p, b), CGate("CX", a, b)])
            sorted_block.extend(diags)
            if sorted_block != orig_block:
                out.extend(sorted_block)
                ops.append(f"EditOp.zzSortBlock {k_tokens}")
                rule_counts["zzSortBlock"] = rule_counts.get("zzSortBlock", 0) + 1
                changed = True
                i = j
                continue

        if j > i:
            out.extend(orig_block)
            ops.append(f"KEEP:{len(orig_block)}")
            i = j
        else:
            out.append(circ[i])
            ops.append("KEEP:1")
            i += 1

    return out, (compress_ops(ops) if changed else None)


def can_merge_or_cancel(g1: CGate, g2: CGate) -> bool:
    if is_self_inv_pair(g1, g2):
        return True
    if g1.kind == "T" and g2.kind == "T" and g1.q1 == g2.q1:
        return True
    if g1.kind == "S" and g2.kind == "S" and g1.q1 == g2.q1:
        return True
    return False


def run_commute_and_reduce_batch(
    circ: List[CGate],
    max_window: int,
    passes: List[List[str]],
    rule_counts: Dict[str, int],
) -> Tuple[List[CGate], bool]:
    """Find maximal non-overlapping intervals [i, j] (i + 1 < j <= i + max_window)
    where circ[i] commutes past circ[i+1..j-1] to a merging/cancelling partner circ[j],
    move every circ[i] rightward in parallel (guaranteed terminating, zero ping-pong!),
    and immediately reduce all newly adjacent pairs."""
    n = len(circ)
    # Protect intact ZZ(T) gadgets from being split apart
    in_zz_t = [False] * n
    k = 0
    while k < n:
        m = match_zz_at(circ, k)
        if m is not None and m[2] == "T":
            in_zz_t[k] = in_zz_t[k + 1] = in_zz_t[k + 2] = True
            k += 3
        else:
            k += 1

    # Greedily collect non-overlapping [i, j] pairs (j < next_i)
    intervals: List[List[int]] = []
    i = 0
    while i < n:
        if in_zz_t[i]:
            i += 1
            continue
        g = circ[i]
        found_j: Optional[int] = None
        limit = min(n, i + max_window + 1)
        for j in range(i + 1, limit):
            if in_zz_t[j]:
                break
            if j > i + 1 and can_merge_or_cancel(g, circ[j]):
                found_j = j
                break
            if not can_commute(g, circ[j]):
                break
        if found_j is not None:
            intervals.append([i, found_j])
            i = found_j + 1
        else:
            i += 1

    if not intervals:
        return circ, False

    # Move all active gates right by 1 per parallel pass until every gate sits at j - 1
    while any(cur < tgt - 1 for cur, tgt in intervals):
        swap_positions = {cur for cur, tgt in intervals if cur < tgt - 1}
        out: List[CGate] = []
        ops: List[str] = []
        idx = 0
        while idx < len(circ):
            if idx in swap_positions:
                out.append(circ[idx + 1])
                out.append(circ[idx])
                ops.append("EditOp.swapAdj")
                rule_counts["swapAdj"] = rule_counts.get("swapAdj", 0) + 1
                idx += 2
            else:
                out.append(circ[idx])
                ops.append("KEEP:1")
                idx += 1
        circ = out
        passes.append(compress_ops(ops))
        for iv in intervals:
            if iv[0] < iv[1] - 1:
                iv[0] += 1

    # Immediately fuse/cancel all newly adjacent pairs
    circ, p_red = run_pass_local_reduce(circ, rule_counts)
    if p_red is not None:
        passes.append(p_red)
    return circ, True


def optimize_with_lean_proof(
    orig: Sequence[CGate],
    max_rounds: int = 24,
    commute_window: int = 16,
) -> Tuple[List[CGate], List[List[str]], Dict[str, int]]:
    """Run our proof-producing ZX/algebraic optimizer and return:
    (optimized_circuit, list_of_lean_edit_passes, rule_counts)."""
    circ = list(orig)
    passes: List[List[str]] = []
    rule_counts: Dict[str, int] = {}

    # Step 1: Canonicalize ZZ orientations
    circ, p = run_pass_canonical_zz(circ)
    if p is not None:
        passes.append(p)
        rule_counts["zzFlip"] = rule_counts.get("zzFlip", 0) + sum(1 for x in p if x == "EditOp.zzFlip")

    # Step 2: Fixed-point loop of local reductions + ZZ block odd-even sorting + parallel partner commutation
    for _ in range(max_rounds):
        any_progress = False

        # 2a. Drain all immediate local reductions
        while True:
            circ, p = run_pass_local_reduce(circ, rule_counts)
            if p is None:
                break
            passes.append(p)
            any_progress = True

        # 2b. Single-pass canonical sort of every contiguous ZZ + diagonal block!
        circ, p_sort = run_pass_zz_sort_blocks(circ, rule_counts)
        if p_sort is not None:
            passes.append(p_sort)
            any_progress = True
            while True:
                circ, p_red = run_pass_local_reduce(circ, rule_counts)
                if p_red is None:
                    break
                passes.append(p_red)

        # 2c. Parallel non-overlapping partner commutation (CX same-ctrl/same-tgt, T/S/Z past CX ctrl, disjoint)
        circ, did_comm = run_commute_and_reduce_batch(circ, commute_window, passes, rule_counts)
        if did_comm:
            any_progress = True

        if not any_progress:
            break

    return circ, passes, rule_counts


# ---------------------------------------------------------------------------
# Lean 4 ZXEngine Library Builder & Zero-Sorry Certificate Verifier
# ---------------------------------------------------------------------------

ZX_ENGINE_LEAN = r"""import QuantumJIT.Circuit

namespace QuantumJIT.ZXEngine

theorem zo_mul_add (c x y : ZOmega) : c * (x + y) = c * x + c * y := by
  cases c; cases x; cases y
  simp only [ZOmega.mul_def, ZOmega.mul, ZOmega.add_def, ZOmega.add, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Int.mul_add, Int.add_mul]; omega)

theorem zo_mul_sub (c x y : ZOmega) : c * (x - y) = c * x - c * y := by
  cases c; cases x; cases y
  simp only [ZOmega.mul_def, ZOmega.mul, ZOmega.sub_def, ZOmega.sub, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Int.mul_sub, Int.sub_mul]; omega)

theorem zo_add_swap_mid (a b c d : ZOmega) : (a + b) + (c + d) = (a + c) + (b + d) := by
  cases a; cases b; cases c; cases d
  simp only [ZOmega.add_def, ZOmega.add, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem zo_add_sub_swap (a b c d : ZOmega) : (a - b) + (c - d) = (a + c) - (b + d) := by
  cases a; cases b; cases c; cases d
  simp only [ZOmega.add_def, ZOmega.add, ZOmega.sub_def, ZOmega.sub, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem zo_sub_add_swap (a b c d : ZOmega) : (a + b) - (c + d) = (a - c) + (b - d) := by
  cases a; cases b; cases c; cases d
  simp only [ZOmega.add_def, ZOmega.add, ZOmega.sub_def, ZOmega.sub, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem zo_sub_sub_swap (a b c d : ZOmega) : (a - b) - (c - d) = (a - c) - (b - d) := by
  cases a; cases b; cases c; cases d
  simp only [ZOmega.sub_def, ZOmega.sub, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem pow2_add_int (a b : Nat) : (2 ^ (a + b) : Int) = (2 ^ a : Int) * (2 ^ b : Int) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

def isDiag {n : Nat} : Gate n → Bool
  | .Z _ | .S _ | .T _ | .CZ _ _ => true
  | _ => false

def diagVal {n : Nat} (g : Gate n) (b : Basis n) : ZOmega :=
  match g with
  | .Z q    => if b q then ZOmega.negOne else ZOmega.one
  | .S q    => if b q then ZOmega.imgI else ZOmega.one
  | .T q    => if b q then ZOmega.omega else ZOmega.one
  | .CZ a c => if a != c && b a && b c then ZOmega.negOne else ZOmega.one
  | _       => ZOmega.one

theorem evalGate_diag {n : Nat} (g : Gate n) (hg : isDiag g = true) (ψ : State n) (b : Basis n) :
    evalGate g ψ b ≈ Amp.mulZ (diagVal g b) (ψ b) := by
  cases g with
  | Z q => simp only [evalGate, diagVal]; cases b q; exact (Amp.mulZ_one _).symm; exact Amp.equiv_refl _
  | S q => simp only [evalGate, diagVal]; cases b q; exact (Amp.mulZ_one _).symm; exact Amp.equiv_refl _
  | T q => simp only [evalGate, diagVal]; cases b q; exact (Amp.mulZ_one _).symm; exact Amp.equiv_refl _
  | CZ a c =>
    simp only [evalGate, diagVal]
    by_cases h : a = c
    · subst h; simp only [ite_true, bne_self_eq_false, Bool.false_and, ite_false]; exact (Amp.mulZ_one _).symm
    · have hne : (a != c) = true := bne_iff_ne.mpr h
      simp only [h, ite_false, hne, Bool.true_and]
      cases b a <;> cases b c
      · exact (Amp.mulZ_one _).symm
      · exact (Amp.mulZ_one _).symm
      · exact (Amp.mulZ_one _).symm
      · exact Amp.equiv_refl _
  | _ => cases hg

def diagIndep {n : Nat} (g : Gate n) (q : Fin n) : Bool :=
  match g with
  | .Z r    => r != q
  | .S r    => r != q
  | .T r    => r != q
  | .CZ a c => (a != q) && (c != q)
  | _       => false

theorem diagVal_setBit {n : Nat} (g : Gate n) (q : Fin n) (v : Bool) (b : Basis n)
    (hi : diagIndep g q = true) :
    diagVal g (setBit b q v) = diagVal g b := by
  cases g with
  | Z r => simp only [diagIndep, bne_iff_ne] at hi; simp [diagVal, setBit_other b q r v hi]
  | S r => simp only [diagIndep, bne_iff_ne] at hi; simp [diagVal, setBit_other b q r v hi]
  | T r => simp only [diagIndep, bne_iff_ne] at hi; simp [diagVal, setBit_other b q r v hi]
  | CZ a c =>
    simp only [diagIndep, Bool.and_eq_true, bne_iff_ne] at hi
    simp [diagVal, setBit_other b q a v hi.1, setBit_other b q c v hi.2]
  | _ => cases hi

theorem diagVal_flipBit {n : Nat} (g : Gate n) (q : Fin n) (b : Basis n)
    (hi : diagIndep g q = true) :
    diagVal g (flipBit b q) = diagVal g b :=
  diagVal_setBit g q (!(b q)) b hi

theorem diag_diag_comm {n : Nat} (g1 g2 : Gate n)
    (h1 : isDiag g1 = true) (h2 : isDiag g2 = true) :
    [g1, g2] ≡ [g2, g1] := by
  intro ψ b; simp only [evalCircuit]
  have l1 := evalGate_diag g2 h2 (evalGate g1 ψ) b
  have l2 := Amp.mulZ_congr (diagVal g2 b) (evalGate_diag g1 h1 ψ b)
  have l3 := Amp.mulZ_mulZ (diagVal g2 b) (diagVal g1 b) (ψ b)
  have r1 := evalGate_diag g1 h1 (evalGate g2 ψ) b
  have r2 := Amp.mulZ_congr (diagVal g1 b) (evalGate_diag g2 h2 ψ b)
  have r3 := Amp.mulZ_mulZ (diagVal g1 b) (diagVal g2 b) (ψ b)
  have hmid : Amp.mulZ (diagVal g2 b * diagVal g1 b) (ψ b) ≈
              Amp.mulZ (diagVal g1 b * diagVal g2 b) (ψ b) := by
    rw [ZOmega.mul_comm]; exact Amp.equiv_refl _
  exact Amp.equiv_trans (Amp.equiv_trans l1 (Amp.equiv_trans l2 l3))
    (Amp.equiv_trans hmid (Amp.equiv_symm (Amp.equiv_trans r1 (Amp.equiv_trans r2 r3))))

theorem diag_x_comm {n : Nat} (g : Gate n) (q : Fin n)
    (hg : isDiag g = true) (hi : diagIndep g q = true) :
    [g, Gate.X q] ≡ [Gate.X q, g] := by
  intro ψ b; simp only [evalCircuit]
  have hl : evalGate (Gate.X q) (evalGate g ψ) b = evalGate g ψ (flipBit b q) := rfl
  rw [hl]
  have h1 := evalGate_diag g hg ψ (flipBit b q)
  rw [diagVal_flipBit g q b hi] at h1
  exact Amp.equiv_trans h1 (evalGate_diag g hg (evalGate (Gate.X q) ψ) b).symm

theorem diag_h_comm {n : Nat} (g : Gate n) (q : Fin n)
    (hg : isDiag g = true) (hi : diagIndep g q = true) :
    [g, Gate.H q] ≡ [Gate.H q, g] := by
  intro ψ b; simp only [evalCircuit]
  have hf := evalGate_diag g hg ψ (setBit b q false)
  have ht := evalGate_diag g hg ψ (setBit b q true)
  rw [diagVal_setBit g q false b hi] at hf
  rw [diagVal_setBit g q true b hi] at ht
  have hr := evalGate_diag g hg (evalGate (Gate.H q) ψ) b
  have hlin_add : ∀ (c : ZOmega) (u v : Amp),
      Amp.mulInvSqrt2 (Amp.add (Amp.mulZ c u) (Amp.mulZ c v)) ≈
      Amp.mulZ c (Amp.mulInvSqrt2 (Amp.add u v)) := by
    intro c u v; unfold Amp.equiv Amp.mulInvSqrt2 Amp.add Amp.mulZ; dsimp only
    apply congrArg (ZOmega.scaleInt _)
    rw [ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right, ← zo_mul_add,
        ← ZOmega.mul_assoc, ZOmega.mul_comm ZOmega.sqrt2 c, ZOmega.mul_assoc]
  have hlin_sub : ∀ (c : ZOmega) (u v : Amp),
      Amp.mulInvSqrt2 (Amp.sub (Amp.mulZ c u) (Amp.mulZ c v)) ≈
      Amp.mulZ c (Amp.mulInvSqrt2 (Amp.sub u v)) := by
    intro c u v; unfold Amp.equiv Amp.mulInvSqrt2 Amp.sub Amp.mulZ; dsimp only
    apply congrArg (ZOmega.scaleInt _)
    rw [ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right, ← zo_mul_sub,
        ← ZOmega.mul_assoc, ZOmega.mul_comm ZOmega.sqrt2 c, ZOmega.mul_assoc]
  simp only [evalGate] at hr ⊢
  cases hb : b q
  · simp only [hb, Bool.false_eq_true, ite_false] at hr ⊢
    exact Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.add_congr hf ht)) (Amp.equiv_trans (hlin_add _ _ _) hr.symm)
  · simp only [hb, ite_true] at hr ⊢
    exact Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.sub_congr hf ht)) (Amp.equiv_trans (hlin_sub _ _ _) hr.symm)

theorem diag_cx_comm {n : Nat} (g : Gate n) (c t : Fin n)
    (hg : isDiag g = true) (hi : diagIndep g t = true) :
    [g, Gate.CX c t] ≡ [Gate.CX c t, g] := by
  intro ψ b; simp only [evalCircuit]
  have hr := evalGate_diag g hg (evalGate (Gate.CX c t) ψ) b
  simp only [evalGate] at hr ⊢
  by_cases hct : c = t
  · simp only [hct, ite_true] at hr ⊢; exact Amp.equiv_trans (evalGate_diag g hg ψ b) hr.symm
  · simp only [hct, ite_false] at hr ⊢
    cases hc : b c
    · simp only [hc, Bool.false_eq_true, ite_false] at hr ⊢; exact Amp.equiv_trans (evalGate_diag g hg ψ b) hr.symm
    · simp only [hc, ite_true] at hr ⊢
      have h1 := evalGate_diag g hg ψ (flipBit b t)
      rw [diagVal_flipBit g t b hi] at h1
      exact Amp.equiv_trans h1 hr.symm

theorem x_x_comm {n : Nat} (q1 q2 : Fin n) : [Gate.X q1, Gate.X q2] ≡ [Gate.X q2, Gate.X q1] := by
  intro ψ b; simp only [evalCircuit, evalGate]
  by_cases h : q1 = q2
  · subst h; exact Amp.equiv_refl _
  · rw [flipBit_comm b q2 q1 (Ne.symm h)]; exact Amp.equiv_refl _

theorem x_h_comm {n : Nat} (qx qh : Fin n) (hne : qx ≠ qh) : [Gate.X qx, Gate.H qh] ≡ [Gate.H qh, Gate.X qx] := by
  intro ψ b; simp only [evalCircuit, evalGate]
  have h1 : flipBit (setBit b qh false) qx = setBit (flipBit b qx) qh false := by
    unfold flipBit; rw [setBit_other b qh qx false hne, setBit_comm b qh qx false (!(b qx)) (Ne.symm hne)]
  have h2 : flipBit (setBit b qh true) qx = setBit (flipBit b qx) qh true := by
    unfold flipBit; rw [setBit_other b qh qx true hne, setBit_comm b qh qx true (!(b qx)) (Ne.symm hne)]
  rw [flipBit_other b qx qh (Ne.symm hne), h1, h2]; exact Amp.equiv_refl _

theorem x_cx_comm {n : Nat} (qx c t : Fin n) (hne : qx ≠ c) : [Gate.X qx, Gate.CX c t] ≡ [Gate.CX c t, Gate.X qx] := by
  intro ψ b; simp only [evalCircuit, evalGate]
  by_cases hct : c = t
  · simp [hct, Amp.equiv_refl]
  · simp only [hct, ite_false, flipBit_other b qx c (Ne.symm hne)]
    cases b c
    · simp [Amp.equiv_refl]
    · simp only [ite_true]
      by_cases hqt : qx = t
      · subst hqt; exact Amp.equiv_refl _
      · rw [flipBit_comm b t qx (Ne.symm hqt)]; exact Amp.equiv_refl _

theorem h_cx_comm {n : Nat} (qh c t : Fin n) (h1 : qh ≠ c) (h2 : qh ≠ t) : [Gate.H qh, Gate.CX c t] ≡ [Gate.CX c t, Gate.H qh] := by
  intro ψ b; simp only [evalCircuit, evalGate]
  by_cases hct : c = t
  · simp [hct, Amp.equiv_refl]
  · simp only [hct, ite_false, setBit_other b qh c false (Ne.symm h1),
               setBit_other b qh c true (Ne.symm h1), flipBit_other b t qh h2]
    cases hc : b c
    · simp [Amp.equiv_refl]
    · have hf : flipBit (setBit b qh false) t = setBit (flipBit b t) qh false := by
        unfold flipBit; rw [setBit_other b qh t false (Ne.symm h2), setBit_comm b qh t false (!(b t)) h2]
      have ht' : flipBit (setBit b qh true) t = setBit (flipBit b t) qh true := by
        unfold flipBit; rw [setBit_other b qh t true (Ne.symm h2), setBit_comm b qh t true (!(b t)) h2]
      simp only [ite_true, hf, ht']; exact Amp.equiv_refl _

theorem cx_cx_comm {n : Nat} (c1 t1 c2 t2 : Fin n) (h1 : c1 ≠ t2) (h2 : c2 ≠ t1) :
    [Gate.CX c1 t1, Gate.CX c2 t2] ≡ [Gate.CX c2 t2, Gate.CX c1 t1] := by
  intro ψ b; simp only [evalCircuit, evalGate]
  by_cases hct1 : c1 = t1
  · simp [hct1, Amp.equiv_refl]
  · by_cases hct2 : c2 = t2
    · simp [hct2, Amp.equiv_refl]
    · simp only [hct1, hct2, ite_false, flipBit_other b t2 c1 h1, flipBit_other b t1 c2 h2]
      cases b c1 <;> cases b c2
      · simp [Amp.equiv_refl]
      · simp [Amp.equiv_refl]
      · simp [Amp.equiv_refl]
      · simp only [ite_true]
        by_cases htt : t1 = t2
        · subst htt; exact Amp.equiv_refl _
        · rw [flipBit_comm b t2 t1 (Ne.symm htt)]; exact Amp.equiv_refl _

theorem cz_self_inverse {n : Nat} (a c : Fin n) : [Gate.CZ a c, Gate.CZ a c] ≡ [] := by
  intro ψ b; simp only [evalCircuit, evalGate]
  by_cases h : a = c
  · simp [h, Amp.equiv_refl]
  · simp only [h, ite_false]
    cases b a <;> cases b c
    · simp [Amp.equiv_refl]
    · simp [Amp.equiv_refl]
    · simp [Amp.equiv_refl]
    · simp only [Bool.and_self, ite_true]
      exact Amp.equiv_trans (Amp.mulZ_mulZ _ _ _) (by rw [ZOmega.negOne_mul_negOne]; exact Amp.mulZ_one _)

private theorem hh_exp_swap (a b c : Nat) :
    (2 ^ (a + b + 1) : Int) * (2 ^ c : Int) = (2 ^ (a + c + 1) : Int) * (2 ^ b : Int) := by
  rw [pow2_add_int, pow2_add_int, pow2_add_int, pow2_add_int]; ac_rfl

private theorem hh_exp_swap2 (a b c : Nat) :
    (2 ^ (a + b + 1) : Int) * (2 ^ c : Int) = (2 ^ (c + b + 1) : Int) * (2 ^ a : Int) := by
  rw [pow2_add_int, pow2_add_int, pow2_add_int, pow2_add_int]; ac_rfl

private theorem amp_hh_aux_pp (x y z w : Amp) :
    Amp.mulInvSqrt2 (Amp.add (Amp.mulInvSqrt2 (Amp.add x y)) (Amp.mulInvSqrt2 (Amp.add z w))) ≈
    Amp.mulInvSqrt2 (Amp.add (Amp.mulInvSqrt2 (Amp.add x z)) (Amp.mulInvSqrt2 (Amp.add y w))) := by
  unfold Amp.equiv Amp.mulInvSqrt2 Amp.add; dsimp only
  have hexp : ((x.exp + y.exp + 1) + (z.exp + w.exp + 1) + 1) =
              ((x.exp + z.exp + 1) + (y.exp + w.exp + 1) + 1) := by omega
  rw [hexp]; apply congrArg (ZOmega.scaleInt _); apply congrArg (ZOmega.mul ZOmega.sqrt2)
  rw [ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right,
      ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right, ← zo_mul_add, ← zo_mul_add]
  apply congrArg (ZOmega.mul ZOmega.sqrt2); simp only [ZOmega.scaleInt_add, ZOmega.scaleInt_scaleInt]
  rw [hh_exp_swap2 z.exp w.exp y.exp, hh_exp_swap z.exp w.exp x.exp,
      hh_exp_swap2 x.exp y.exp w.exp, hh_exp_swap x.exp y.exp z.exp]
  have c1 : z.exp + x.exp = x.exp + z.exp := Nat.add_comm _ _
  have c2 : w.exp + y.exp = y.exp + w.exp := Nat.add_comm _ _
  rw [c1, c2, zo_add_swap_mid]

private theorem amp_hh_aux_pm (x y z w : Amp) :
    Amp.mulInvSqrt2 (Amp.add (Amp.mulInvSqrt2 (Amp.sub x y)) (Amp.mulInvSqrt2 (Amp.sub z w))) ≈
    Amp.mulInvSqrt2 (Amp.sub (Amp.mulInvSqrt2 (Amp.add x z)) (Amp.mulInvSqrt2 (Amp.add y w))) := by
  unfold Amp.equiv Amp.mulInvSqrt2 Amp.add Amp.sub; dsimp only
  have hexp : ((x.exp + y.exp + 1) + (z.exp + w.exp + 1) + 1) =
              ((x.exp + z.exp + 1) + (y.exp + w.exp + 1) + 1) := by omega
  rw [hexp]; apply congrArg (ZOmega.scaleInt _); apply congrArg (ZOmega.mul ZOmega.sqrt2)
  rw [ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right,
      ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right, ← zo_mul_add, ← zo_mul_sub]
  apply congrArg (ZOmega.mul ZOmega.sqrt2); simp only [ZOmega.scaleInt_add, ZOmega.scaleInt_sub, ZOmega.scaleInt_scaleInt]
  rw [hh_exp_swap2 z.exp w.exp y.exp, hh_exp_swap z.exp w.exp x.exp,
      hh_exp_swap2 x.exp y.exp w.exp, hh_exp_swap x.exp y.exp z.exp]
  have c1 : z.exp + x.exp = x.exp + z.exp := Nat.add_comm _ _
  have c2 : w.exp + y.exp = y.exp + w.exp := Nat.add_comm _ _
  rw [c1, c2, zo_add_sub_swap]

private theorem amp_hh_aux_mp (x y z w : Amp) :
    Amp.mulInvSqrt2 (Amp.sub (Amp.mulInvSqrt2 (Amp.add x y)) (Amp.mulInvSqrt2 (Amp.add z w))) ≈
    Amp.mulInvSqrt2 (Amp.add (Amp.mulInvSqrt2 (Amp.sub x z)) (Amp.mulInvSqrt2 (Amp.sub y w))) := by
  unfold Amp.equiv Amp.mulInvSqrt2 Amp.add Amp.sub; dsimp only
  have hexp : ((x.exp + y.exp + 1) + (z.exp + w.exp + 1) + 1) =
              ((x.exp + z.exp + 1) + (y.exp + w.exp + 1) + 1) := by omega
  rw [hexp]; apply congrArg (ZOmega.scaleInt _); apply congrArg (ZOmega.mul ZOmega.sqrt2)
  rw [ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right,
      ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right, ← zo_mul_sub, ← zo_mul_add]
  apply congrArg (ZOmega.mul ZOmega.sqrt2); simp only [ZOmega.scaleInt_add, ZOmega.scaleInt_sub, ZOmega.scaleInt_scaleInt]
  rw [hh_exp_swap2 z.exp w.exp y.exp, hh_exp_swap z.exp w.exp x.exp,
      hh_exp_swap2 x.exp y.exp w.exp, hh_exp_swap x.exp y.exp z.exp]
  have c1 : z.exp + x.exp = x.exp + z.exp := Nat.add_comm _ _
  have c2 : w.exp + y.exp = y.exp + w.exp := Nat.add_comm _ _
  rw [c1, c2, zo_sub_add_swap]

private theorem amp_hh_aux_mm (x y z w : Amp) :
    Amp.mulInvSqrt2 (Amp.sub (Amp.mulInvSqrt2 (Amp.sub x y)) (Amp.mulInvSqrt2 (Amp.sub z w))) ≈
    Amp.mulInvSqrt2 (Amp.sub (Amp.mulInvSqrt2 (Amp.sub x z)) (Amp.mulInvSqrt2 (Amp.sub y w))) := by
  unfold Amp.equiv Amp.mulInvSqrt2 Amp.sub; dsimp only
  have hexp : ((x.exp + y.exp + 1) + (z.exp + w.exp + 1) + 1) =
              ((x.exp + z.exp + 1) + (y.exp + w.exp + 1) + 1) := by omega
  rw [hexp]; apply congrArg (ZOmega.scaleInt _); apply congrArg (ZOmega.mul ZOmega.sqrt2)
  rw [ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right,
      ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right, ← zo_mul_sub, ← zo_mul_sub]
  apply congrArg (ZOmega.mul ZOmega.sqrt2); simp only [ZOmega.scaleInt_sub, ZOmega.scaleInt_scaleInt]
  rw [hh_exp_swap2 z.exp w.exp y.exp, hh_exp_swap z.exp w.exp x.exp,
      hh_exp_swap2 x.exp y.exp w.exp, hh_exp_swap x.exp y.exp z.exp]
  have c1 : z.exp + x.exp = x.exp + z.exp := Nat.add_comm _ _
  have c2 : w.exp + y.exp = y.exp + w.exp := Nat.add_comm _ _
  rw [c1, c2, zo_sub_sub_swap]

theorem h_h_comm {n : Nat} (q1 q2 : Fin n) (hne : q1 ≠ q2) :
    [Gate.H q1, Gate.H q2] ≡ [Gate.H q2, Gate.H q1] := by
  intro ψ b; simp only [evalCircuit, evalGate]
  simp only [setBit_other b q2 q1 false hne, setBit_other b q2 q1 true hne,
             setBit_other b q1 q2 false (Ne.symm hne), setBit_other b q1 q2 true (Ne.symm hne),
             setBit_comm b q2 q1 false false (Ne.symm hne), setBit_comm b q2 q1 false true (Ne.symm hne),
             setBit_comm b q2 q1 true false (Ne.symm hne), setBit_comm b q2 q1 true true (Ne.symm hne)]
  cases b q1 <;> cases b q2
  · exact amp_hh_aux_pp _ _ _ _
  · exact amp_hh_aux_mp _ _ _ _
  · exact amp_hh_aux_pm _ _ _ _
  · exact amp_hh_aux_mm _ _ _ _

def diagCommNonDiag {n : Nat} (gd gn : Gate n) : Bool :=
  match gn with
  | .X q => diagIndep gd q | .H q => diagIndep gd q | .CX _ t => diagIndep gd t | _ => false

theorem diagCommNonDiag_sound {n : Nat} (gd gn : Gate n)
    (hd : isDiag gd = true) (h : diagCommNonDiag gd gn = true) : [gd, gn] ≡ [gn, gd] := by
  cases gn with
  | X q => exact diag_x_comm gd q hd h
  | H q => exact diag_h_comm gd q hd h
  | CX c t => exact diag_cx_comm gd c t hd h
  | _ => cases h

def nonDiagComm {n : Nat} (g1 g2 : Gate n) : Bool :=
  match g1, g2 with
  | .X _, .X _ => true
  | .X qx, .H qh => qx != qh | .H qh, .X qx => qx != qh
  | .X qx, .CX c _ => qx != c | .CX c _, .X qx => qx != c
  | .H q1, .H q2 => q1 != q2
  | .H qh, .CX c t => (qh != c) && (qh != t) | .CX c t, .H qh => (qh != c) && (qh != t)
  | .CX c1 t1, .CX c2 t2 => (c1 != t2) && (c2 != t1)
  | _, _ => false

theorem nonDiagComm_sound {n : Nat} (g1 g2 : Gate n) (h : nonDiagComm g1 g2 = true) :
    [g1, g2] ≡ [g2, g1] := by
  cases g1 with
  | X q1 =>
    cases g2 with
    | X q2 => exact x_x_comm q1 q2
    | H q2 => exact x_h_comm q1 q2 (bne_iff_ne.mp h)
    | CX c t => exact x_cx_comm q1 c t (bne_iff_ne.mp h)
    | _ => cases h
  | H q1 =>
    cases g2 with
    | X q2 => exact (x_h_comm q2 q1 (bne_iff_ne.mp h)).symm
    | H q2 => exact h_h_comm q1 q2 (bne_iff_ne.mp h)
    | CX c t => simp only [nonDiagComm, Bool.and_eq_true, bne_iff_ne] at h; exact h_cx_comm q1 c t h.1 h.2
    | _ => cases h
  | CX c1 t1 =>
    cases g2 with
    | X q2 => exact (x_cx_comm q2 c1 t1 (bne_iff_ne.mp h)).symm
    | H q2 => simp only [nonDiagComm, Bool.and_eq_true, bne_iff_ne] at h; exact (h_cx_comm q2 c1 t1 h.1 h.2).symm
    | CX c2 t2 => simp only [nonDiagComm, Bool.and_eq_true, bne_iff_ne] at h; exact cx_cx_comm c1 t1 c2 t2 h.1 h.2
    | _ => cases h
  | _ => cases h

def canCommute {n : Nat} (g1 g2 : Gate n) : Bool :=
  if isDiag g1 then (if isDiag g2 then true else diagCommNonDiag g1 g2)
  else if isDiag g2 then diagCommNonDiag g2 g1
  else nonDiagComm g1 g2

theorem canCommute_sound {n : Nat} (g1 g2 : Gate n) (h : canCommute g1 g2 = true) : [g1, g2] ≡ [g2, g1] := by
  unfold canCommute at h
  cases h1 : isDiag g1 <;> rw [h1] at h
  · simp only [Bool.false_eq_true, ite_false] at h
    cases h2 : isDiag g2 <;> rw [h2] at h
    · simp only [Bool.false_eq_true, ite_false] at h; exact nonDiagComm_sound g1 g2 h
    · simp only [ite_true] at h; exact (diagCommNonDiag_sound g2 g1 h2 h).symm
  · simp only [ite_true] at h
    cases h2 : isDiag g2 <;> rw [h2] at h
    · simp only [Bool.false_eq_true, ite_false] at h; exact diagCommNonDiag_sound g1 g2 h1 h
    · exact diag_diag_comm g1 g2 h1 h2

inductive ZPhase where | T | S | Z deriving DecidableEq, Repr

def ZPhase.toGate {n : Nat} (q : Fin n) : ZPhase → Gate n
  | .T => Gate.T q | .S => Gate.S q | .Z => Gate.Z q

def ZPhase.val : ZPhase → ZOmega
  | .T => ZOmega.omega | .S => ZOmega.imgI | .Z => ZOmega.negOne

def zzCirc {n : Nat} (a b : Fin n) (p : ZPhase) : Circuit n :=
  [Gate.CX a b, p.toGate b, Gate.CX a b]

theorem eval_zzCirc {n : Nat} (a b : Fin n) (p : ZPhase) (hne : a ≠ b) (ψ : State n) (st : Basis n) :
    evalCircuit (zzCirc a b p) ψ st ≈ Amp.mulZ (if xor (st a) (st b) then p.val else ZOmega.one) (ψ st) := by
  unfold zzCirc; simp only [evalCircuit, evalGate, hne, ite_false]
  cases ha : st a
  · simp only [Bool.false_eq_true, ite_false, Bool.false_xor]
    cases p <;> simp only [ZPhase.toGate, ZPhase.val, evalGate, ha, Bool.false_eq_true, ite_false] <;> cases st b <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      first | exact Amp.equiv_refl _ | exact (Amp.mulZ_one _).symm
  · simp only [ite_true, Bool.true_xor]
    cases p <;> simp only [ZPhase.toGate, ZPhase.val, evalGate, flipBit_other st b a hne, ha,
                           flipBit_same, flipBit_flipBit, ite_true] <;> cases hb : st b <;>
      simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] <;>
      first | exact Amp.equiv_refl _ | exact (Amp.mulZ_one _).symm

theorem zz_flip {n : Nat} (a b : Fin n) (p : ZPhase) (hne : a ≠ b) : zzCirc a b p ≡ zzCirc b a p := by
  intro ψ st
  have h1 := eval_zzCirc a b p hne ψ st; rw [Bool.xor_comm (st a) (st b)] at h1
  exact Amp.equiv_trans h1 (eval_zzCirc b a p (Ne.symm hne) ψ st).symm

theorem zz_zz_comm {n : Nat} (a b c d : Fin n) (p q : ZPhase) (hab : a ≠ b) (hcd : c ≠ d) :
    (zzCirc a b p ++ zzCirc c d q) ≡ (zzCirc c d q ++ zzCirc a b p) := by
  intro ψ st; rw [evalCircuit_append, evalCircuit_append]
  let z1 := if xor (st a) (st b) then p.val else ZOmega.one
  let z2 := if xor (st c) (st d) then q.val else ZOmega.one
  have l1 := eval_zzCirc c d q hcd (evalCircuit (zzCirc a b p) ψ) st
  have l2 := Amp.mulZ_congr z2 (eval_zzCirc a b p hab ψ st)
  have l3 := Amp.mulZ_mulZ z2 z1 (ψ st)
  have r1 := eval_zzCirc a b p hab (evalCircuit (zzCirc c d q) ψ) st
  have r2 := Amp.mulZ_congr z1 (eval_zzCirc c d q hcd ψ st)
  have r3 := Amp.mulZ_mulZ z1 z2 (ψ st)
  have hmid : Amp.mulZ (z2 * z1) (ψ st) ≈ Amp.mulZ (z1 * z2) (ψ st) := by
    rw [ZOmega.mul_comm]; exact Amp.equiv_refl _
  exact Amp.equiv_trans (Amp.equiv_trans l1 (Amp.equiv_trans l2 l3))
    (Amp.equiv_trans hmid (Amp.equiv_symm (Amp.equiv_trans r1 (Amp.equiv_trans r2 r3))))

theorem zz_diag_comm {n : Nat} (a b : Fin n) (p : ZPhase) (hab : a ≠ b) (g : Gate n) (hg : isDiag g = true) :
    (zzCirc a b p ++ [g]) ≡ (g :: zzCirc a b p) := by
  intro ψ st; rw [evalCircuit_append]; simp only [evalCircuit]
  let z1 := if xor (st a) (st b) then p.val else ZOmega.one
  let z2 := diagVal g st
  have l1 := evalGate_diag g hg (evalCircuit (zzCirc a b p) ψ) st
  have l2 := Amp.mulZ_congr z2 (eval_zzCirc a b p hab ψ st)
  have l3 := Amp.mulZ_mulZ z2 z1 (ψ st)
  have r1 := eval_zzCirc a b p hab (evalGate g ψ) st
  have r2 := Amp.mulZ_congr z1 (evalGate_diag g hg ψ st)
  have r3 := Amp.mulZ_mulZ z1 z2 (ψ st)
  have hmid : Amp.mulZ (z2 * z1) (ψ st) ≈ Amp.mulZ (z1 * z2) (ψ st) := by
    rw [ZOmega.mul_comm]; exact Amp.equiv_refl _
  exact Amp.equiv_trans (Amp.equiv_trans l1 (Amp.equiv_trans l2 l3))
    (Amp.equiv_trans hmid (Amp.equiv_symm (Amp.equiv_trans r1 (Amp.equiv_trans r2 r3))))

theorem zz_merge_tt {n : Nat} (a b : Fin n) (hab : a ≠ b) : (zzCirc a b .T ++ zzCirc a b .T) ≡ zzCirc a b .S := by
  intro ψ st; rw [evalCircuit_append]
  let c := if xor (st a) (st b) then ZPhase.T.val else ZOmega.one
  have l1 := eval_zzCirc a b .T hab (evalCircuit (zzCirc a b .T) ψ) st
  have l2 := Amp.mulZ_congr c (eval_zzCirc a b .T hab ψ st)
  have l3 := Amp.mulZ_mulZ c c (ψ st)
  have hmid : Amp.mulZ (c * c) (ψ st) ≈
              Amp.mulZ (if xor (st a) (st b) then ZPhase.S.val else ZOmega.one) (ψ st) := by
    dsimp only [c]; cases xor (st a) (st b)
    · simp only [Bool.false_eq_true, ite_false, ZOmega.one_mul]; exact Amp.equiv_refl _
    · simp only [ite_true, ZPhase.val, ZOmega.omega_mul_omega]; exact Amp.equiv_refl _
  exact Amp.equiv_trans (Amp.equiv_trans l1 (Amp.equiv_trans l2 l3)) (Amp.equiv_trans hmid (eval_zzCirc a b .S hab ψ st).symm)

theorem zz_merge_ss {n : Nat} (a b : Fin n) (hab : a ≠ b) : (zzCirc a b .S ++ zzCirc a b .S) ≡ zzCirc a b .Z := by
  intro ψ st; rw [evalCircuit_append]
  let c := if xor (st a) (st b) then ZPhase.S.val else ZOmega.one
  have l1 := eval_zzCirc a b .S hab (evalCircuit (zzCirc a b .S) ψ) st
  have l2 := Amp.mulZ_congr c (eval_zzCirc a b .S hab ψ st)
  have l3 := Amp.mulZ_mulZ c c (ψ st)
  have hmid : Amp.mulZ (c * c) (ψ st) ≈
              Amp.mulZ (if xor (st a) (st b) then ZPhase.Z.val else ZOmega.one) (ψ st) := by
    dsimp only [c]; cases xor (st a) (st b)
    · simp only [Bool.false_eq_true, ite_false, ZOmega.one_mul]; exact Amp.equiv_refl _
    · simp only [ite_true, ZPhase.val, ZOmega.imgI_mul_imgI]; exact Amp.equiv_refl _
  exact Amp.equiv_trans (Amp.equiv_trans l1 (Amp.equiv_trans l2 l3)) (Amp.equiv_trans hmid (eval_zzCirc a b .Z hab ψ st).symm)

theorem zz_s_to_cz {n : Nat} (a b : Fin n) (hab : a ≠ b) : zzCirc a b .S ≡ [Gate.S a, Gate.S b, Gate.CZ a b] := by
  intro ψ st; have h1 := eval_zzCirc a b .S hab ψ st; simp only [evalCircuit, evalGate, hab, ite_false]
  cases ha : st a <;> cases hb : st b
  · simp only [ha, hb, Bool.false_xor, Bool.false_and, Bool.false_eq_true, ite_false] at h1 ⊢; exact Amp.equiv_trans h1 (Amp.mulZ_one _)
  · simp only [ha, hb, Bool.false_xor, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, ZPhase.val] at h1 ⊢; exact h1
  · simp only [ha, hb, Bool.true_xor, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, ZPhase.val] at h1 ⊢; exact h1
  · simp only [ha, hb, Bool.true_xor, Bool.and_self, Bool.false_eq_true, ite_false, ite_true] at h1 ⊢
    have h2 := Amp.equiv_trans h1 (Amp.mulZ_one _)
    have hr := Amp.equiv_trans (Amp.mulZ_congr ZOmega.negOne (Amp.mulZ_mulZ ZOmega.imgI ZOmega.imgI (ψ st)))
                 (Amp.equiv_trans (Amp.mulZ_mulZ ZOmega.negOne (ZOmega.imgI * ZOmega.imgI) (ψ st))
                   (by rw [ZOmega.imgI_mul_imgI, ZOmega.negOne_mul_negOne]; exact Amp.mulZ_one _))
    exact Amp.equiv_trans h2 hr.symm

theorem zz_z_to_zz {n : Nat} (a b : Fin n) (hab : a ≠ b) : zzCirc a b .Z ≡ [Gate.Z a, Gate.Z b] := by
  intro ψ st; have h1 := eval_zzCirc a b .Z hab ψ st; simp only [evalCircuit, evalGate]
  cases ha : st a <;> cases hb : st b
  · simp only [ha, hb, Bool.false_xor, Bool.false_eq_true, ite_false] at h1 ⊢; exact Amp.equiv_trans h1 (Amp.mulZ_one _)
  · simp only [ha, hb, Bool.false_xor, Bool.false_eq_true, ite_false, ite_true, ZPhase.val] at h1 ⊢; exact h1
  · simp only [ha, hb, Bool.true_xor, Bool.false_eq_true, ite_false, ite_true, ZPhase.val] at h1 ⊢; exact h1
  · simp only [ha, hb, Bool.true_xor, Bool.false_eq_true, ite_false, ite_true] at h1 ⊢
    have h2 := Amp.equiv_trans h1 (Amp.mulZ_one _)
    have hr := Amp.equiv_trans (Amp.mulZ_mulZ ZOmega.negOne ZOmega.negOne (ψ st))
                 (by rw [ZOmega.negOne_mul_negOne]; exact Amp.mulZ_one _)
    exact Amp.equiv_trans h2 hr.symm

inductive EditOp where
  | keep (k : Nat) | swapAdj | cancel2 | fuseTT | fuseSS | hCxHToCz
  | zzFlip | zzSwap | zzSwapDiagR | zzSwapDiagL | zzMergeTT | zzMergeSS | zzSToCz | zzZToZZ
  | zzSortBlock (k : Nat)
  deriving DecidableEq, Repr

def zphaseRank : ZPhase → Nat
  | .T => 0 | .S => 1 | .Z => 2

def zzLe {n : Nat} (z1 z2 : Fin n × Fin n × ZPhase) : Bool :=
  let (a1, b1, p1) := z1
  let (a2, b2, p2) := z2
  if a1.val != a2.val then Nat.blt a1.val a2.val
  else if b1.val != b2.val then Nat.blt b1.val b2.val
  else Nat.ble (zphaseRank p1) (zphaseRank p2)

def diagRank {n : Nat} : Gate n → Nat × Nat × Nat
  | .T q => (0, q.val, 0)
  | .S q => (1, q.val, 0)
  | .Z q => (2, q.val, 0)
  | .CZ a b => (3, a.val, b.val)
  | _ => (4, 0, 0)

def diagLe {n : Nat} (g1 g2 : Gate n) : Bool :=
  let (k1, a1, b1) := diagRank g1
  let (k2, a2, b2) := diagRank g2
  if k1 != k2 then Nat.blt k1 k2
  else if a1 != a2 then Nat.blt a1 a2
  else Nat.ble b1 b2

def concatZZ {n : Nat} : List (Fin n × Fin n × ZPhase) → Circuit n
  | [] => []
  | (a, b, p) :: zs => zzCirc a b p ++ concatZZ zs

def allZZNe {n : Nat} : List (Fin n × Fin n × ZPhase) → Prop
  | [] => True
  | (a, b, _) :: zs => a ≠ b ∧ allZZNe zs

def allDiag {n : Nat} : Circuit n → Prop
  | [] => True
  | g :: gs => isDiag g = true ∧ allDiag gs

def insertZZ {n : Nat} (z : Fin n × Fin n × ZPhase) :
    List (Fin n × Fin n × ZPhase) → List (Fin n × Fin n × ZPhase)
  | [] => [z]
  | w :: ws => if zzLe z w then z :: w :: ws else w :: insertZZ z ws

theorem insertZZ_allNe {n : Nat} (a b : Fin n) (p : ZPhase) (hab : a ≠ b)
    (zs : List (Fin n × Fin n × ZPhase)) (hzs : allZZNe zs) :
    allZZNe (insertZZ (a, b, p) zs) := by
  induction zs with
  | nil => exact ⟨hab, trivial⟩
  | cons w ws ih =>
    rcases w with ⟨c, d, q⟩
    rcases hzs with ⟨hcd, hws⟩
    simp only [insertZZ]
    split
    · exact ⟨hab, hcd, hws⟩
    · exact ⟨hcd, ih hws⟩

theorem insertZZ_sound {n : Nat} (a b : Fin n) (p : ZPhase) (hab : a ≠ b)
    (zs : List (Fin n × Fin n × ZPhase)) (hzs : allZZNe zs) :
    (zzCirc a b p ++ concatZZ zs) ≡ concatZZ (insertZZ (a, b, p) zs) := by
  induction zs with
  | nil => exact CircuitEquiv.refl _
  | cons w ws ih =>
    rcases w with ⟨c, d, q⟩
    rcases hzs with ⟨hcd, hws⟩
    simp only [insertZZ, concatZZ]
    split
    · exact CircuitEquiv.refl _
    · simp only [concatZZ]
      have h1 : (zzCirc a b p ++ (zzCirc c d q ++ concatZZ ws)) ≡
                ((zzCirc c d q ++ zzCirc a b p) ++ concatZZ ws) := by
        rw [← List.append_assoc]
        exact CircuitEquiv.append (zz_zz_comm a b c d p q hab hcd) (CircuitEquiv.refl _)
      have h2 : (zzCirc c d q ++ (zzCirc a b p ++ concatZZ ws)) ≡
                (zzCirc c d q ++ concatZZ (insertZZ (a, b, p) ws)) :=
        CircuitEquiv.append (CircuitEquiv.refl _) (ih hws)
      rw [List.append_assoc] at h1
      exact CircuitEquiv.trans h1 h2

def insertDiag {n : Nat} (g : Gate n) : Circuit n → Circuit n
  | [] => [g]
  | h :: hs => if diagLe g h then g :: h :: hs else h :: insertDiag g hs

theorem insertDiag_allDiag {n : Nat} (g : Gate n) (hg : isDiag g = true)
    (ds : Circuit n) (hds : allDiag ds) : allDiag (insertDiag g ds) := by
  induction ds with
  | nil => exact ⟨hg, trivial⟩
  | cons h hs ih =>
    rcases hds with ⟨hh, hhs⟩
    simp only [insertDiag]
    split
    · exact ⟨hg, hh, hhs⟩
    · exact ⟨hh, ih hhs⟩

theorem insertDiag_sound {n : Nat} (g : Gate n) (hg : isDiag g = true)
    (ds : Circuit n) (hds : allDiag ds) :
    (g :: ds) ≡ insertDiag g ds := by
  induction ds with
  | nil => exact CircuitEquiv.refl _
  | cons h hs ih =>
    rcases hds with ⟨hh, hhs⟩
    simp only [insertDiag]
    split
    · exact CircuitEquiv.refl _
    · have h1 : ([g, h] ++ hs) ≡ ([h, g] ++ hs) :=
        CircuitEquiv.append (diag_diag_comm g h hg hh) (CircuitEquiv.refl hs)
      have h2 : ([h] ++ (g :: hs)) ≡ ([h] ++ insertDiag g hs) :=
        CircuitEquiv.append (CircuitEquiv.refl [h]) (ih hhs)
      exact CircuitEquiv.trans h1 h2

theorem zz_comm_allDiag {n : Nat} (a b : Fin n) (p : ZPhase) (hab : a ≠ b)
    (ds : Circuit n) (hds : allDiag ds) :
    (ds ++ zzCirc a b p) ≡ (zzCirc a b p ++ ds) := by
  induction ds with
  | nil => simp only [List.nil_append, List.append_nil]; exact CircuitEquiv.refl _
  | cons g gs ih =>
    rcases hds with ⟨hg, hgs⟩
    have h1 : ([g] ++ (gs ++ zzCirc a b p)) ≡ ([g] ++ (zzCirc a b p ++ gs)) :=
      CircuitEquiv.append (CircuitEquiv.refl [g]) (ih hgs)
    have h2 : ((g :: zzCirc a b p) ++ gs) ≡ ((zzCirc a b p ++ [g]) ++ gs) :=
      CircuitEquiv.append (zz_diag_comm a b p hab g hg).symm (CircuitEquiv.refl gs)
    simp only [List.cons_append, List.nil_append] at h1 h2
    rw [List.append_assoc] at h2
    exact CircuitEquiv.trans h1 h2

theorem concatZZ_comm_diag {n : Nat} (zs : List (Fin n × Fin n × ZPhase)) (hzs : allZZNe zs)
    (g : Gate n) (hg : isDiag g = true) :
    (g :: concatZZ zs) ≡ (concatZZ zs ++ [g]) := by
  induction zs with
  | nil => exact CircuitEquiv.refl _
  | cons w ws ih =>
    rcases w with ⟨a, b, p⟩
    rcases hzs with ⟨hab, hws⟩
    simp only [concatZZ]
    have h1 : ((g :: zzCirc a b p) ++ concatZZ ws) ≡ ((zzCirc a b p ++ [g]) ++ concatZZ ws) :=
      CircuitEquiv.append (zz_diag_comm a b p hab g hg).symm (CircuitEquiv.refl _)
    have h2 : (zzCirc a b p ++ (g :: concatZZ ws)) ≡ (zzCirc a b p ++ (concatZZ ws ++ [g])) :=
      CircuitEquiv.append (CircuitEquiv.refl _) (ih hws)
    rw [List.append_assoc] at h1
    simp only [List.cons_append, List.nil_append] at h1 h2
    rw [List.append_assoc]
    exact CircuitEquiv.trans h1 h2

def toZPhase {n : Nat} (q : Fin n) : Gate n → Option ZPhase
  | .T r => if r == q then some .T else none
  | .S r => if r == q then some .S else none
  | .Z r => if r == q then some .Z else none
  | _    => none

theorem toZPhase_sound {n : Nat} {q : Fin n} {g : Gate n} {p : ZPhase}
    (h : toZPhase q g = some p) : g = p.toGate q := by
  cases g with
  | T r => simp only [toZPhase] at h; split at h; (rename_i e; simp only [beq_iff_eq] at e; subst e; cases h; rfl); cases h
  | S r => simp only [toZPhase] at h; split at h; (rename_i e; simp only [beq_iff_eq] at e; subst e; cases h; rfl); cases h
  | Z r => simp only [toZPhase] at h; split at h; (rename_i e; simp only [beq_iff_eq] at e; subst e; cases h; rfl); cases h
  | _ => cases h

def matchZZ {n : Nat} : Circuit n → Option (Fin n × Fin n × ZPhase × Circuit n)
  | .CX a1 b1 :: gp :: .CX a2 b2 :: rest =>
    if a1 == a2 && b1 == b2 && a1 != b1 then
      match toZPhase b1 gp with
      | some p => some (a1, b1, p, rest)
      | none => none
    else none
  | _ => none

theorem matchZZ_sound {n : Nat} {c : Circuit n} {a b : Fin n} {p : ZPhase} {rest : Circuit n}
    (h : matchZZ c = some (a, b, p, rest)) : c = zzCirc a b p ++ rest ∧ a ≠ b := by
  cases c with
  | nil => cases h
  | cons g1 r1 =>
    cases g1 <;> try (simp only [matchZZ] at h; cases h)
    cases r1 with
    | nil => cases h
    | cons gp r2 =>
      cases r2 with
      | nil => cases h
      | cons g3 tl =>
        cases g3 <;> try (simp only [matchZZ] at h; cases h)
        simp only [matchZZ] at h
        split at h
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
          rcases hc with ⟨⟨rfl, rfl⟩, hne⟩
          cases hp : toZPhase _ gp with
          | none => rw [hp] at h; cases h
          | some p' => rw [hp] at h; cases h; rw [toZPhase_sound hp]; exact ⟨rfl, hne⟩
        · cases h

def takeKeep {n : Nat} : Nat → Circuit n → Option (Circuit n × Circuit n)
  | 0, c => some ([], c)
  | k + 1, g :: gs =>
    match takeKeep k gs with
    | some (hd, tl) => some (g :: hd, tl)
    | none => none
  | _ + 1, [] => none

theorem takeKeep_sound {n : Nat} (k : Nat) (c hd tl : Circuit n)
    (h : takeKeep k c = some (hd, tl)) : c = hd ++ tl := by
  induction k generalizing c hd tl with
  | zero => cases h; rfl
  | succ k ih =>
    cases c with
    | nil => cases h
    | cons g gs =>
      simp only [takeKeep] at h
      cases hrec : takeKeep k gs with
      | none => rw [hrec] at h; cases h
      | some p =>
        rcases p with ⟨p1, p2⟩; rw [hrec] at h; cases h
        exact congrArg (List.cons g) (ih gs p1 tl hrec)

def isSelfInvPair {n : Nat} : Gate n → Gate n → Bool
  | .X a, .X b => a == b
  | .Z a, .Z b => a == b
  | .H a, .H b => a == b
  | .CX c1 t1, .CX c2 t2 => (c1 == c2) && (t1 == t2)
  | .CZ a1 b1, .CZ a2 b2 => (a1 == a2) && (b1 == b2)
  | _, _ => false

theorem isSelfInvPair_sound {n : Nat} (g1 g2 : Gate n) (h : isSelfInvPair g1 g2 = true) :
    [g1, g2] ≡ [] := by
  cases g1 with
  | X a => cases g2 with | X b => simp only [isSelfInvPair, beq_iff_eq] at h; subst h; exact x_self_inverse _ | _ => cases h
  | Z a => cases g2 with | Z b => simp only [isSelfInvPair, beq_iff_eq] at h; subst h; exact z_self_inverse _ | _ => cases h
  | H a => cases g2 with | H b => simp only [isSelfInvPair, beq_iff_eq] at h; subst h; exact h_self_inverse _ | _ => cases h
  | CX c1 t1 => cases g2 with | CX c2 t2 => simp only [isSelfInvPair, Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; exact cx_self_inverse _ _ | _ => cases h
  | CZ a1 b1 => cases g2 with | CZ a2 b2 => simp only [isSelfInvPair, Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; exact cz_self_inverse _ _ | _ => cases h
  | _ => cases h

def parseSortBlock {n : Nat} :
    Nat → Circuit n → List (Fin n × Fin n × ZPhase) → Circuit n →
    Option (List (Fin n × Fin n × ZPhase) × Circuit n × Circuit n)
  | 0, c, zzs, ds => some (zzs, ds, c)
  | k + 1, c, zzs, ds =>
    match matchZZ c with
    | some (a, b, p, rest) => parseSortBlock k rest (insertZZ (a, b, p) zzs) ds
    | none =>
      match c with
      | g :: rest =>
        if isDiag g then parseSortBlock k rest zzs (insertDiag g ds) else none
      | [] => none

theorem parseSortBlock_sound {n : Nat} (k : Nat) (c : Circuit n)
    (zzs : List (Fin n × Fin n × ZPhase)) (ds : Circuit n)
    (hzs : allZZNe zzs) (hds : allDiag ds)
    (zzs' : List (Fin n × Fin n × ZPhase)) (ds' rest : Circuit n)
    (h : parseSortBlock k c zzs ds = some (zzs', ds', rest)) :
    (concatZZ zzs ++ ds ++ c) ≡ (concatZZ zzs' ++ ds' ++ rest) := by
  induction k generalizing c zzs ds with
  | zero => cases h; exact CircuitEquiv.refl _
  | succ k ih =>
    simp only [parseSortBlock] at h
    cases hm : matchZZ c with
    | some q =>
      rcases q with ⟨a, b, p, r1⟩
      rw [hm] at h; dsimp only at h
      rcases matchZZ_sound hm with ⟨rfl, hab⟩
      have hstep : (concatZZ zzs ++ ds ++ (zzCirc a b p ++ r1)) ≡
                   (concatZZ (insertZZ (a, b, p) zzs) ++ ds ++ r1) := by
        have h1 : (concatZZ zzs ++ (ds ++ zzCirc a b p) ++ r1) ≡
                  (concatZZ zzs ++ (zzCirc a b p ++ ds) ++ r1) :=
          CircuitEquiv.context (concatZZ zzs) r1 (zz_comm_allDiag a b p hab ds hds)
        have h2 : (concatZZ zzs ++ zzCirc a b p) ≡ (zzCirc a b p ++ concatZZ zzs) := by
          clear h1 h ih
          induction zzs with
          | nil => simp only [concatZZ, List.nil_append, List.append_nil]; exact CircuitEquiv.refl _
          | cons w ws ihz =>
            rcases w with ⟨c1, d1, p1⟩; rcases hzs with ⟨hc1, hws⟩
            simp only [concatZZ]
            have ha := CircuitEquiv.append (CircuitEquiv.refl (zzCirc c1 d1 p1)) (ihz hws)
            have hb := CircuitEquiv.append (zz_zz_comm c1 d1 a b p1 p hc1 hab) (CircuitEquiv.refl (concatZZ ws))
            simp only [List.append_assoc] at ha hb ⊢
            exact CircuitEquiv.trans ha hb
        have h3 : (concatZZ zzs ++ zzCirc a b p) ≡ concatZZ (insertZZ (a, b, p) zzs) :=
          CircuitEquiv.trans h2 (insertZZ_sound a b p hab zzs hzs)
        have h4 : ((concatZZ zzs ++ zzCirc a b p) ++ (ds ++ r1)) ≡
                  (concatZZ (insertZZ (a, b, p) zzs) ++ (ds ++ r1)) :=
          CircuitEquiv.append h3 (CircuitEquiv.refl _)
        simp only [List.append_assoc] at h1 h4 ⊢
        exact CircuitEquiv.trans h1 h4
      exact CircuitEquiv.trans hstep
        (ih r1 (insertZZ (a, b, p) zzs) ds (insertZZ_allNe a b p hab zzs hzs) hds h)
    | none =>
      rw [hm] at h; dsimp only at h
      cases c with
      | nil => cases h
      | cons g r1 =>
        dsimp only at h; split at h
        · rename_i hg
          have hstep : (concatZZ zzs ++ ds ++ (g :: r1)) ≡
                       (concatZZ zzs ++ insertDiag g ds ++ r1) := by
            have hcomm : (ds ++ [g]) ≡ (g :: ds) := by
              clear h ih
              induction ds with
              | nil => exact CircuitEquiv.refl _
              | cons d0 drest ihd =>
                rcases hds with ⟨hd0, hdrest⟩
                have ha : ([d0] ++ (drest ++ [g])) ≡ ([d0] ++ (g :: drest)) :=
                  CircuitEquiv.append (CircuitEquiv.refl [d0]) (ihd hdrest)
                have hb : ([d0, g] ++ drest) ≡ ([g, d0] ++ drest) :=
                  CircuitEquiv.append (diag_diag_comm d0 g hd0 hg) (CircuitEquiv.refl drest)
                exact CircuitEquiv.trans ha hb
            have h1 : (ds ++ [g]) ≡ insertDiag g ds :=
              CircuitEquiv.trans hcomm (insertDiag_sound g hg ds hds)
            have h2 := CircuitEquiv.context (concatZZ zzs) r1 h1
            simp only [List.append_assoc, List.cons_append, List.nil_append] at h2 ⊢
            exact h2
          exact CircuitEquiv.trans hstep
            (ih r1 zzs (insertDiag g ds) hzs (insertDiag_allDiag g hg ds hds) h)
        · cases h

def stepOp {n : Nat} (op : EditOp) (c : Circuit n) : Option (Circuit n × Circuit n) :=
  match op with
  | .keep k => takeKeep k c
  | .zzSortBlock k =>
    match parseSortBlock k c [] [] with
    | some (zzs, ds, rest) => some (concatZZ zzs ++ ds, rest)
    | none => none
  | .swapAdj =>
    match c with
    | g1 :: g2 :: rest => if canCommute g1 g2 then some ([g2, g1], rest) else none
    | _ => none
  | .cancel2 =>
    match c with
    | g1 :: g2 :: rest => if isSelfInvPair g1 g2 then some ([], rest) else none
    | _ => none
  | .fuseTT =>
    match c with
    | .T q1 :: .T q2 :: rest => if q1 == q2 then some ([.S q1], rest) else none
    | _ => none
  | .fuseSS =>
    match c with
    | .S q1 :: .S q2 :: rest => if q1 == q2 then some ([.Z q1], rest) else none
    | _ => none
  | .hCxHToCz =>
    match c with
    | .H t1 :: .CX c1 t2 :: .H t3 :: rest =>
      if t1 == t2 && t2 == t3 && c1 != t1 then some ([.CZ c1 t1], rest) else none
    | _ => none
  | .zzFlip =>
    match matchZZ c with
    | some (a, b, p, rest) => some (zzCirc b a p, rest)
    | none => none
  | .zzSwap =>
    match matchZZ c with
    | some (a, b, p1, r1) =>
      match matchZZ r1 with
      | some (c1, d1, p2, rest) => some (zzCirc c1 d1 p2 ++ zzCirc a b p1, rest)
      | none => none
    | none => none
  | .zzSwapDiagR =>
    match matchZZ c with
    | some (a, b, p, gd :: rest) => if isDiag gd then some (gd :: zzCirc a b p, rest) else none
    | _ => none
  | .zzSwapDiagL =>
    match c with
    | gd :: r1 =>
      if isDiag gd then
        match matchZZ r1 with
        | some (a, b, p, rest) => some (zzCirc a b p ++ [gd], rest)
        | none => none
      else none
    | _ => none
  | .zzMergeTT =>
    match matchZZ c with
    | some (a1, b1, .T, r1) =>
      match matchZZ r1 with
      | some (a2, b2, .T, rest) =>
        if a1 == a2 && b1 == b2 then some (zzCirc a1 b1 .S, rest) else none
      | _ => none
    | _ => none
  | .zzMergeSS =>
    match matchZZ c with
    | some (a1, b1, .S, r1) =>
      match matchZZ r1 with
      | some (a2, b2, .S, rest) =>
        if a1 == a2 && b1 == b2 then some (zzCirc a1 b1 .Z, rest) else none
      | _ => none
    | _ => none
  | .zzSToCz =>
    match matchZZ c with
    | some (a, b, .S, rest) => some ([.S a, .S b, .CZ a b], rest)
    | _ => none
  | .zzZToZZ =>
    match matchZZ c with
    | some (a, b, .Z, rest) => some ([.Z a, .Z b], rest)
    | _ => none

theorem stepOp_sound {n : Nat} (op : EditOp) (c pre tl : Circuit n)
    (h : stepOp op c = some (pre, tl)) : c ≡ pre ++ tl := by
  cases op with
  | keep k => rw [takeKeep_sound k c pre tl h]; exact CircuitEquiv.refl _
  | zzSortBlock k =>
    simp only [stepOp] at h
    cases hp : parseSortBlock k c [] [] with
    | none => rw [hp] at h; cases h
    | some q =>
      rcases q with ⟨zzs', ds', rest⟩; rw [hp] at h; cases h
      have hres := parseSortBlock_sound k c [] [] trivial trivial zzs' ds' tl hp
      simp only [concatZZ, List.nil_append] at hres
      exact hres
  | swapAdj =>
    cases c with | nil => cases h | cons g1 r1 =>
    cases r1 with | nil => cases h | cons g2 rest =>
    simp only [stepOp] at h; split at h
    · rename_i hc; cases h; exact CircuitEquiv.append (canCommute_sound g1 g2 hc) (CircuitEquiv.refl _)
    · cases h
  | cancel2 =>
    cases c with | nil => cases h | cons g1 r1 =>
    cases r1 with | nil => cases h | cons g2 rest =>
    simp only [stepOp] at h; split at h
    · rename_i hc; cases h; exact CircuitEquiv.append (isSelfInvPair_sound g1 g2 hc) (CircuitEquiv.refl _)
    · cases h
  | fuseTT =>
    cases c with | nil => cases h | cons g1 r1 =>
    cases g1 <;> try (simp only [stepOp] at h; cases h)
    cases r1 with | nil => cases h | cons g2 rest =>
    cases g2 <;> try (simp only [stepOp] at h; cases h)
    simp only [stepOp] at h; split at h
    · rename_i hc; simp only [beq_iff_eq] at hc; subst hc; cases h
      exact CircuitEquiv.append (t_t_eq_s _) (CircuitEquiv.refl _)
    · cases h
  | fuseSS =>
    cases c with | nil => cases h | cons g1 r1 =>
    cases g1 <;> try (simp only [stepOp] at h; cases h)
    cases r1 with | nil => cases h | cons g2 rest =>
    cases g2 <;> try (simp only [stepOp] at h; cases h)
    simp only [stepOp] at h; split at h
    · rename_i hc; simp only [beq_iff_eq] at hc; subst hc; cases h
      exact CircuitEquiv.append (s_s_eq_z _) (CircuitEquiv.refl _)
    · cases h
  | hCxHToCz =>
    cases c with | nil => cases h | cons g1 r1 =>
    cases g1 <;> try (simp only [stepOp] at h; cases h)
    cases r1 with | nil => cases h | cons g2 r2 =>
    cases g2 <;> try (simp only [stepOp] at h; cases h)
    cases r2 with | nil => cases h | cons g3 rest =>
    cases g3 <;> try (simp only [stepOp] at h; cases h)
    simp only [stepOp] at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
      rcases hc with ⟨⟨rfl, rfl⟩, hne⟩; cases h
      exact CircuitEquiv.append (cx_h_conjugate_cz _ _ hne) (CircuitEquiv.refl _)
    · cases h
  | zzFlip =>
    simp only [stepOp] at h
    cases hm : matchZZ c with
    | none => rw [hm] at h; cases h
    | some q =>
      rcases q with ⟨a, b, p, rest⟩; rw [hm] at h; cases h
      rcases matchZZ_sound hm with ⟨rfl, hne⟩
      exact CircuitEquiv.append (zz_flip a b p hne) (CircuitEquiv.refl _)
  | zzSwap =>
    simp only [stepOp] at h
    cases hm1 : matchZZ c with
    | none => rw [hm1] at h; cases h
    | some q1 =>
      rcases q1 with ⟨a, b, p1, r1⟩; rw [hm1] at h; dsimp only at h
      cases hm2 : matchZZ r1 with
      | none => rw [hm2] at h; cases h
      | some q2 =>
        rcases q2 with ⟨c1, d1, p2, rest⟩; rw [hm2] at h; cases h
        rcases matchZZ_sound hm1 with ⟨rfl, hne1⟩
        rcases matchZZ_sound hm2 with ⟨rfl, hne2⟩
        rw [← List.append_assoc]
        exact CircuitEquiv.append (zz_zz_comm a b c1 d1 p1 p2 hne1 hne2) (CircuitEquiv.refl _)
  | zzSwapDiagR =>
    simp only [stepOp] at h
    cases hm : matchZZ c with
    | none => rw [hm] at h; cases h
    | some q =>
      rcases q with ⟨a, b, p, r1⟩; rw [hm] at h
      cases r1 with | nil => cases h | cons gd rest =>
      dsimp only at h; split at h
      · rename_i hd; cases h
        rcases matchZZ_sound hm with ⟨rfl, hne⟩
        have hsplit : zzCirc a b p ++ gd :: tl = (zzCirc a b p ++ [gd]) ++ tl := by simp [List.append_assoc]
        rw [hsplit]
        exact CircuitEquiv.append (zz_diag_comm a b p hne gd hd) (CircuitEquiv.refl _)
      · cases h
  | zzSwapDiagL =>
    cases c with | nil => cases h | cons gd r1 =>
    simp only [stepOp] at h; split at h
    · rename_i hd
      cases hm : matchZZ r1 with
      | none => rw [hm] at h; cases h
      | some q =>
        rcases q with ⟨a, b, p, rest⟩; rw [hm] at h; cases h
        rcases matchZZ_sound hm with ⟨rfl, hne⟩
        exact CircuitEquiv.append (zz_diag_comm a b p hne gd hd).symm (CircuitEquiv.refl _)
    · cases h
  | zzMergeTT =>
    simp only [stepOp] at h
    cases hm1 : matchZZ c with
    | none => rw [hm1] at h; cases h
    | some q1 =>
      rcases q1 with ⟨a1, b1, p1, r1⟩; rw [hm1] at h
      cases p1 <;> try (dsimp only at h; cases h)
      dsimp only at h
      cases hm2 : matchZZ r1 with
      | none => rw [hm2] at h; cases h
      | some q2 =>
        rcases q2 with ⟨a2, b2, p2, rest⟩; rw [hm2] at h
        cases p2 <;> try (dsimp only at h; cases h)
        dsimp only at h; split at h
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨rfl, rfl⟩; cases h
          rcases matchZZ_sound hm1 with ⟨rfl, hne⟩
          rcases matchZZ_sound hm2 with ⟨rfl, _⟩
          rw [← List.append_assoc]
          exact CircuitEquiv.append (zz_merge_tt a1 b1 hne) (CircuitEquiv.refl _)
        · cases h
  | zzMergeSS =>
    simp only [stepOp] at h
    cases hm1 : matchZZ c with
    | none => rw [hm1] at h; cases h
    | some q1 =>
      rcases q1 with ⟨a1, b1, p1, r1⟩; rw [hm1] at h
      cases p1 <;> try (dsimp only at h; cases h)
      dsimp only at h
      cases hm2 : matchZZ r1 with
      | none => rw [hm2] at h; cases h
      | some q2 =>
        rcases q2 with ⟨a2, b2, p2, rest⟩; rw [hm2] at h
        cases p2 <;> try (dsimp only at h; cases h)
        dsimp only at h; split at h
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨rfl, rfl⟩; cases h
          rcases matchZZ_sound hm1 with ⟨rfl, hne⟩
          rcases matchZZ_sound hm2 with ⟨rfl, _⟩
          rw [← List.append_assoc]
          exact CircuitEquiv.append (zz_merge_ss a1 b1 hne) (CircuitEquiv.refl _)
        · cases h
  | zzSToCz =>
    simp only [stepOp] at h
    cases hm : matchZZ c with
    | none => rw [hm] at h; cases h
    | some q =>
      rcases q with ⟨a, b, p, rest⟩; rw [hm] at h
      cases p with
      | S =>
        cases h
        rcases matchZZ_sound hm with ⟨rfl, hne⟩
        exact CircuitEquiv.append (zz_s_to_cz a b hne) (CircuitEquiv.refl _)
      | _ => cases h
  | zzZToZZ =>
    simp only [stepOp] at h
    cases hm : matchZZ c with
    | none => rw [hm] at h; cases h
    | some q =>
      rcases q with ⟨a, b, p, rest⟩; rw [hm] at h
      cases p with
      | Z =>
        cases h
        rcases matchZZ_sound hm with ⟨rfl, hne⟩
        exact CircuitEquiv.append (zz_z_to_zz a b hne) (CircuitEquiv.refl _)
      | _ => cases h

def applyPass {n : Nat} : List EditOp → Circuit n → Option (Circuit n)
  | [], [] => some []
  | [], _ :: _ => none
  | op :: ops, c =>
    match stepOp op c with
    | some (pre, tl) =>
      match applyPass ops tl with
      | some rest => some (pre ++ rest)
      | none => none
    | none => none

theorem applyPass_sound {n : Nat} (ops : List EditOp) (c out : Circuit n)
    (h : applyPass ops c = some out) : c ≡ out := by
  induction ops generalizing c out with
  | nil => cases c with | nil => cases h; exact CircuitEquiv.refl [] | cons _ _ => cases h
  | cons op ops ih =>
    simp only [applyPass] at h
    cases hs : stepOp op c with
    | none => rw [hs] at h; cases h
    | some p =>
      rcases p with ⟨pre, tl⟩
      rw [hs] at h; dsimp only at h
      cases hr : applyPass ops tl with
      | none => rw [hr] at h; cases h
      | some rest =>
        rw [hr] at h; cases h
        exact CircuitEquiv.trans (stepOp_sound op c pre tl hs)
          (CircuitEquiv.append (CircuitEquiv.refl pre) (ih tl rest hr))

def applyPasses {n : Nat} : List (List EditOp) → Circuit n → Option (Circuit n)
  | [], c => some c
  | p :: ps, c =>
    match applyPass p c with
    | some c' => applyPasses ps c'
    | none => none

theorem applyPasses_sound {n : Nat} (ps : List (List EditOp)) (c out : Circuit n)
    (h : applyPasses ps c = some out) : c ≡ out := by
  induction ps generalizing c with
  | nil => cases h; exact CircuitEquiv.refl _
  | cons p ps ih =>
    simp only [applyPasses] at h
    cases hp : applyPass p c with
    | none => rw [hp] at h; cases h
    | some c' => rw [hp] at h; exact CircuitEquiv.trans (applyPass_sound p c c' hp) (ih c' h)

end QuantumJIT.ZXEngine
"""


def build_zx_engine_olean(lean_root: Path, work_dir: Path, lean_bin: str = LEAN_BIN) -> float:
    """Compile ZXEngine.lean once to .olean (zero sorry, verified against QuantumJIT.Circuit)."""
    work_dir.mkdir(parents=True, exist_ok=True)
    src_path = work_dir / "ZXEngine.lean"
    olean_path = work_dir / "ZXEngine.olean"
    src_path.write_text(ZX_ENGINE_LEAN)
    lean_path = f"{lean_root / '.lake' / 'build' / 'lib' / 'lean'}:{work_dir}"
    env = dict(os.environ, LEAN_PATH=lean_path)
    t0 = time.perf_counter()
    res = subprocess.run(
        [lean_bin, "-R", str(work_dir), "-o", str(olean_path), str(src_path)],
        cwd=str(work_dir),
        env=env,
        capture_output=True,
        text=True,
    )
    dt_ms = (time.perf_counter() - t0) * 1000.0
    if res.returncode != 0:
        raise RuntimeError(f"ZXEngine.lean build failed:\n{res.stdout}\n{res.stderr}")
    return dt_ms


def emit_and_verify_zx_cert(
    lean_root: Path,
    work_dir: Path,
    cert_name: str,
    n_qubits: int,
    orig: Sequence[CGate],
    opt: Sequence[CGate],
    passes: Sequence[Sequence[str]],
    lean_bin: str = LEAN_BIN,
) -> Tuple[bool, float, str, str]:
    """Emit a zero-sorry Lean 4 certificate proving `origCirc ≡ optCirc` at `n_qubits`
    and compile-verify it with Lean 4.20.0 + `#print axioms` audit."""
    orig_str = "[\n  " + ",\n  ".join(g.to_lean() for g in orig) + "\n]" if orig else "[]"
    opt_str = "[\n  " + ",\n  ".join(g.to_lean() for g in opt) + "\n]" if opt else "[]"
    pass_strs = ["[" + ", ".join(p) + "]" for p in passes]
    passes_str = "[\n  " + ",\n  ".join(pass_strs) + "\n]" if pass_strs else "[]"

    src = f"""import QuantumJIT.Circuit
import ZXEngine

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace QuantumJIT.ZXCert_{cert_name}
open QuantumJIT.ZXEngine

abbrev N : Nat := {n_qubits}
abbrev q (k : Nat) : Fin N := Fin.ofNat' N k

def origCirc : Circuit N := {orig_str}

def optCirc : Circuit N := {opt_str}

def proofPasses : List (List EditOp) := {passes_str}

theorem zx_opt_verified : origCirc ≡ optCirc :=
  applyPasses_sound proofPasses origCirc optCirc rfl

#print axioms zx_opt_verified

end QuantumJIT.ZXCert_{cert_name}
"""
    cert_path = work_dir / f"ZXCert_{cert_name}.lean"
    cert_path.write_text(src)
    lean_path = f"{lean_root / '.lake' / 'build' / 'lib' / 'lean'}:{work_dir}"
    env = dict(os.environ, LEAN_PATH=lean_path)
    t0 = time.perf_counter()
    res = subprocess.run(
        [lean_bin, str(cert_path)],
        cwd=str(lean_root),
        env=env,
        capture_output=True,
        text=True,
    )
    dt_ms = (time.perf_counter() - t0) * 1000.0
    out_txt = (res.stdout + "\n" + res.stderr).strip()
    axioms_line = ""
    for line in out_txt.splitlines():
        if "depends on axioms:" in line:
            axioms_line = line.strip()
    return (res.returncode == 0, dt_ms, axioms_line, out_txt)


# ---------------------------------------------------------------------------
# Benchmark Circuit Generators (50, 80, 127, and 200 Qubits!)
# ---------------------------------------------------------------------------

def gen_qaoa_clifford_t(n_qubits: int, seed: int = 101) -> List[CGate]:
    """QAOA-Clifford+T circuit: 2 layers of ZZ(pi/4)/ZZ(pi/2) phase gadgets on overlapping
    ring + chord edges with reversed orientations, interleaved diagonal T/S/Z layers, and
    H-CX-H blocks (exposing ZX gadget merging, ZZ(S)->CZ extraction, and T*T->S folding)."""
    rng = random.Random(seed + n_qubits)
    gates: List[CGate] = []
    # Initial H layer on subset
    for q in range(0, n_qubits, 2):
        gates.append(CGate("H", q))

    # Build a rich set of edges scaling smoothly with n_qubits (kept compact for fast 200q Lean check)
    n_edges = min(40, max(16, n_qubits // 4))
    edges = [(i % n_qubits, (i + 1) % n_qubits) for i in range(n_edges)]
    # Add overlapping chords
    chords = [(i % n_qubits, (i + 2) % n_qubits) for i in range(0, n_edges, 2)]

    # Layer 1: ZZ(T) gadgets + diagonal T gates
    for u, v in edges:
        gates.extend([CGate("CX", u, v), CGate("T", v), CGate("CX", u, v)])
        if rng.random() < 0.5:
            gates.append(CGate("T", u))
    for u, v in chords:
        gates.extend([CGate("CX", u, v), CGate("S", v), CGate("CX", u, v)])

    # Layer 2: Overlapping ZZ(T) gadgets (some reversed orientation!) + T gates on shared qubits
    layer2_edges = list(edges)
    rng.shuffle(layer2_edges)
    for idx, (u, v) in enumerate(layer2_edges[: int(n_edges * 0.75)]):
        if idx % 2 == 0:
            gates.extend([CGate("CX", v, u), CGate("T", u), CGate("CX", v, u)])
        else:
            gates.extend([CGate("CX", u, v), CGate("T", v), CGate("CX", u, v)])
    for u, v in chords[: len(chords) // 2]:
        gates.extend([CGate("CX", u, v), CGate("S", v), CGate("CX", u, v)])

    # Final H-CX-H conjugation & H cancellation layer
    for i in range(0, min(12, n_qubits - 1), 2):
        gates.extend([CGate("H", i + 1), CGate("CX", i, i + 1), CGate("H", i + 1)])
    for q in range(0, min(16, n_qubits), 2):
        gates.append(CGate("T", q))
        gates.append(CGate("T", q))
    return gates


def gen_entangling_ladder_t(n_qubits: int, seed: int = 202) -> List[CGate]:
    """Entangling Ladder + T-layers: CX ladder with diagonal T/S/Z on controls,
    same-control & same-target commuting CXs exposing hidden CX*CX->I and T*T->S->Z->I
    cancellations, plus H-CX-H -> CZ blocks."""
    rng = random.Random(seed + n_qubits)
    gates: List[CGate] = []
    n_blocks = min(36, max(16, n_qubits // 4))
    step = max(1, (n_qubits - 3) // n_blocks)

    for b in range(n_blocks):
        q0 = (b * step) % (n_qubits - 2)
        q1 = q0 + 1
        q2 = q0 + 2
        if b % 3 == 0:
            # T on control commuting past CX + same-control CXs exposing CX*CX and T*T->S!
            gates.extend([
                CGate("T", q0),
                CGate("CX", q0, q1),
                CGate("CX", q0, q2),
                CGate("T", q0),
                CGate("CX", q0, q1),
            ])
        elif b % 3 == 1:
            # Same-target CX commutation + S*S->Z + H-CX-H -> CZ
            gates.extend([
                CGate("H", q1),
                CGate("CX", q0, q1),
                CGate("H", q1),
                CGate("S", q0),
                CGate("CX", q0, q2),
                CGate("CX", q1, q2),
                CGate("S", q0),
                CGate("CX", q0, q2),
            ])
        else:
            # Disjoint + ZZ(T) pair + H*H and X*X cancellations
            gates.extend([
                CGate("H", q0),
                CGate("X", q2),
                CGate("H", q0),
                CGate("X", q2),
                CGate("T", q1),
                CGate("CX", q1, q2),
                CGate("T", q1),
                CGate("CX", q1, q0),
                CGate("T", q1),
                CGate("T", q1),
            ])
        if rng.random() < 0.35:
            gates.extend([CGate("Z", q0), CGate("Z", q0)])
    return gates


def gen_random_phase_gadget_clifford_t(n_qubits: int, seed: int = 303) -> List[CGate]:
    """Random Clifford+T Phase-Gadget Circuits: randomized blocks of overlapping ZZ(T)/ZZ(S)
    phase gadgets, interleaved diagonal T/S/Z/CZ gates, and H/X/CX Clifford frames."""
    rng = random.Random(seed + n_qubits)
    gates: List[CGate] = []
    n_blocks = 4
    pairs_per_block = min(14, max(8, n_qubits // 12))

    for blk in range(n_blocks):
        base = (blk * (n_qubits // n_blocks)) % max(1, n_qubits - 12)
        span = min(n_qubits - base, max(12, n_qubits // 3))
        local_qs = [base + (i % span) for i in range(min(span, 24))]

        # Pick a pool of distinct pairs so repeated gadgets occur naturally
        pool: List[Tuple[int, int]] = []
        for _ in range(pairs_per_block):
            a, b = rng.sample(local_qs, 2)
            pool.append((min(a, b), max(a, b)))

        # Emit shuffled phase-gadget block (each pool pair appears 1–3 times with random orientation)
        emitted: List[Tuple[int, int, str]] = []
        for a, b in pool:
            reps = rng.choice([2, 2, 2, 1, 3])
            for _ in range(reps):
                if rng.random() < 0.5:
                    emitted.append((a, b, "T"))
                else:
                    emitted.append((b, a, "T"))
        rng.shuffle(emitted)

        for idx, (u, v, ph) in enumerate(emitted):
            gates.extend([CGate("CX", u, v), CGate(ph, v), CGate("CX", u, v)])
            if idx % 3 == 0:
                gates.append(CGate("T", rng.choice(local_qs)))
            elif idx % 5 == 0:
                gates.append(CGate("S", rng.choice(local_qs)))

        # Clifford frame between blocks
        for i in range(0, min(6, len(local_qs) - 1), 2):
            u, v = local_qs[i], local_qs[i + 1]
            gates.extend([CGate("H", v), CGate("CX", u, v), CGate("H", v)])

    return gates


def gen_qft_inspired_clifford_t(n_qubits: int = 50, seed: int = 404) -> List[CGate]:
    """50-qubit QFT-inspired Clifford+T circuit: banded controlled-phase layers
    using Hadamards, Clifford+T controlled-phase gadgets [T c, T t, CX c t, T t, CX c t]
    and [S c, S t, CX c t, S t, CX c t], plus mirrored/adjacent phase cancellation bands."""
    gates: List[CGate] = []
    # Banded QFT-like structure (band width 2 -> realistic approximate QFT in Clifford+T)
    for q in range(n_qubits):
        gates.append(CGate("H", q))
        if q + 1 < n_qubits:
            # Approximate CRZ(pi/2) + CRZ(pi/4) phase polynomial structure
            gates.extend([
                CGate("S", q),
                CGate("S", q + 1),
                CGate("CX", q, q + 1),
                CGate("S", q + 1),
                CGate("CX", q, q + 1),
            ])
        if q + 2 < n_qubits and q % 2 == 0:
            gates.extend([
                CGate("T", q),
                CGate("T", q + 2),
                CGate("CX", q, q + 2),
                CGate("T", q + 2),
                CGate("CX", q, q + 2),
                # Second phase gadget on same pair (e.g., QFT + phase-oracle + QFT-like overlap)
                CGate("CX", q + 2, q),
                CGate("T", q),
                CGate("CX", q + 2, q),
            ])
        if q + 1 < n_qubits and q % 3 == 0:
            # H-CX-H -> CZ native block
            gates.extend([CGate("H", q + 1), CGate("CX", q, q + 1), CGate("H", q + 1)])
    return gates


# ---------------------------------------------------------------------------
# 6-Qubit Exact Dense Unitary Cross-Check (Qiskit Operator.equiv)
# ---------------------------------------------------------------------------

def verify_small_unitary_equivalence() -> None:
    n = 6
    circ = [
        CGate("H", 0),
        CGate("CX", 0, 1), CGate("T", 1), CGate("CX", 0, 1),
        CGate("CX", 1, 2), CGate("T", 2), CGate("CX", 1, 2),
        CGate("T", 0),
        CGate("CX", 1, 0), CGate("T", 0), CGate("CX", 1, 0),  # merges with (0,1) -> ZZ(S) -> [S,S,CZ]!
        CGate("CX", 2, 1), CGate("T", 1), CGate("CX", 2, 1),  # merges with (1,2) -> ZZ(S) -> [S,S,CZ]!
        CGate("CX", 3, 4), CGate("S", 4), CGate("CX", 3, 4),
        CGate("CX", 4, 3), CGate("S", 3), CGate("CX", 4, 3),  # merges to ZZ(Z) -> [Z, Z]!
        CGate("H", 5), CGate("CX", 4, 5), CGate("H", 5),      # -> CZ 4 5!
        CGate("T", 3), CGate("CX", 3, 5), CGate("CX", 3, 4), CGate("T", 3), CGate("CX", 3, 5),
        CGate("X", 2), CGate("H", 0), CGate("X", 2),
    ]
    opt, passes, rc = optimize_with_lean_proof(circ)
    op1 = Operator(cgates_to_qiskit(n, circ))
    op2 = Operator(cgates_to_qiskit(n, opt))
    assert op1.equiv(op2), "Dense 6-qubit unitary mismatch in optimize_with_lean_proof!"
    # Also check PyZX basic_optimization matches
    c_zx = cgates_to_pyzx(n, circ)
    c_zx_opt = zx.optimize.basic_optimization(c_zx.to_basic_gates())
    print(f"[Sanity Check] 6q Qiskit Operator.equiv(orig, lean_zx_opt) = True | "
          f"orig={circuit_stats(circ)} -> lean_opt={circuit_stats(opt)} (passes={len(passes)}, rules={rc}) | "
          f"pyzx_basic={pyzx_stats(c_zx_opt)}")


# ---------------------------------------------------------------------------
# Main Benchmark Runner
# ---------------------------------------------------------------------------

def _pyzx_worker(mode: str, nq: int, orig_tuples: List[Tuple[str, int, Optional[int]]], q_out: "mp.Queue[Dict[str, object]]") -> None:
    try:
        circ = [CGate(k, a, b) for k, a, b in orig_tuples]
        c_zx = cgates_to_pyzx(nq, circ)
        t0 = time.perf_counter()
        if mode == "full_optimize":
            c_out = zx.optimize.full_optimize(c_zx.to_basic_gates())
            dt_ms = (time.perf_counter() - t0) * 1000.0
            q_out.put({**pyzx_stats(c_out), "time_ms": round(dt_ms, 1), "verified": False})
        elif mode == "full_reduce":
            g_zx = c_zx.to_graph()
            zx.simplify.full_reduce(g_zx)
            c_ext = zx.extract_circuit(g_zx.copy())
            dt_ms = (time.perf_counter() - t0) * 1000.0
            q_out.put({
                **pyzx_stats(c_ext),
                "time_ms": round(dt_ms, 1),
                "verified": False,
                "note": "Graph-level ZX spider/pivot/lcomp + Gaussian extraction (alters structure; no Lean proof)",
            })
    except Exception as exc:
        q_out.put({"error": str(exc), "verified": False})


FULL_OPTIMIZE_TIMEOUT_S = 120.0
FULL_REDUCE_TIMEOUT_S = 120.0


def run_pyzx_with_timeout(
    mode: str,
    nq: int,
    orig_circ: Sequence[CGate],
    timeout_s: float = 25.0,
) -> Dict[str, object]:
    orig_tuples = [(g.kind, g.q1, g.q2) for g in orig_circ]
    ctx = mp.get_context("fork")
    q_out: "mp.Queue[Dict[str, object]]" = ctx.Queue()
    proc = ctx.Process(target=_pyzx_worker, args=(mode, nq, orig_tuples, q_out))
    proc.start()
    proc.join(timeout=timeout_s)
    if proc.is_alive():
        proc.terminate()
        proc.join(timeout=2.0)
        if proc.is_alive():
            proc.kill()
            proc.join()
        return {
            "timeout": True,
            "timeout_s": timeout_s,
            "verified": False,
            "note": f"PyZX {mode} exceeded {timeout_s:.0f}s wall-clock limit at {nq} qubits",
        }
    if not q_out.empty():
        return q_out.get()
    return {"error": "worker exited without result", "verified": False}


def run_pyzx_lean_benchmark(
    lean_root: Path,
    work_dir: Path,
    out_json: Path,
) -> Dict[str, object]:
    verify_small_unitary_equivalence()

    print("\nBuilding Lean 4 ZXEngine library once (importing QuantumJIT.Circuit, zero sorry)...")
    engine_build_ms = build_zx_engine_olean(lean_root, work_dir)
    print(f"  [QED] ZXEngine.olean built in {engine_build_ms:.1f} ms")

    benchmarks: List[Tuple[str, str, int, List[CGate]]] = []
    for nq in (50, 80, 127, 200):
        benchmarks.append((f"QAOA_CliffordT_{nq}q", "QAOA-Clifford+T", nq, gen_qaoa_clifford_t(nq)))
        benchmarks.append((f"Ladder_T_{nq}q", "Entangling Ladder + T", nq, gen_entangling_ladder_t(nq)))
        benchmarks.append((f"Rand_PhaseGadget_{nq}q", "Random Phase-Gadget", nq, gen_random_phase_gadget_clifford_t(nq)))
    benchmarks.append(("QFT_Inspired_50q", "QFT-Inspired Clifford+T", 50, gen_qft_inspired_clifford_t(50)))

    rows: List[Dict[str, object]] = []
    print("\n" + "=" * 144)
    print(f"{'Benchmark':24s} {'Q':>4s} | {'Original (Tot/2Q/T/1Q)':>22s} | "
          f"{'PyZX basic (Tot/2Q/T)':>21s} | {'PyZX full (Tot/2Q/T)':>21s} | "
          f"{'Lean-ZX (Tot/2Q/T/1Q)':>22s} | {'Lean4 ms':>9s}")
    print("=" * 144)

    for tag, family, nq, orig_circ in benchmarks:
        st_orig = circuit_stats(orig_circ)

        # 1. PyZX basic_optimization (unverified)
        c_zx = cgates_to_pyzx(nq, orig_circ)
        t0 = time.perf_counter()
        c_basic = zx.optimize.basic_optimization(c_zx.to_basic_gates())
        pyzx_basic_ms = (time.perf_counter() - t0) * 1000.0
        st_basic = pyzx_stats(c_basic)

        # 2. PyZX full_optimize.  The limit is generous on purpose: the repo's own Lean check of
        #    a single certificate can take ~30 s, so a 25 s cut-off for the baseline was unfair.
        st_full_info = run_pyzx_with_timeout("full_optimize", nq, orig_circ, timeout_s=FULL_OPTIMIZE_TIMEOUT_S)

        # 3. PyZX full_reduce + extract_circuit, on EVERY circuit (it is the standard PyZX
        #    T-count reduction and finishes in seconds at these sizes).
        full_reduce_info = run_pyzx_with_timeout("full_reduce", nq, orig_circ, timeout_s=FULL_REDUCE_TIMEOUT_S)

        # 4. Our Proof-Producing Lean 4 ZX/Algebraic Pass
        t0 = time.perf_counter()
        opt_circ, proof_passes, rule_counts = optimize_with_lean_proof(orig_circ)
        opt_ms = (time.perf_counter() - t0) * 1000.0
        st_ours = circuit_stats(opt_circ)

        # 5. Emit & Compile-Verify Zero-Sorry Lean 4 Certificate on Lean 4.20.0!
        ok, lean_ms, axioms_line, lean_out = emit_and_verify_zx_cert(
            lean_root, work_dir, tag, nq, orig_circ, opt_circ, proof_passes
        )
        if not ok:
            raise RuntimeError(f"Lean 4 certificate FAILED for {tag}:\n{lean_out[:1200]}")
        # Whitelist, not blacklist: the certificate must report its axioms, and they may only be
        # `propext` / `Quot.sound` (a project-declared `axiom` would otherwise slip through).
        if "depends on axioms:" not in axioms_line:
            raise RuntimeError(f"No `#print axioms` report for {tag}; refusing to count it as verified")
        _ax = {x.strip() for x in axioms_line.split("depends on axioms:", 1)[1].strip().strip("[]").split(",") if x.strip()}
        if not _ax <= {"propext", "Quot.sound"}:
            raise RuntimeError(f"Unexpected axioms for {tag}: {axioms_line}")

        def pct_delta(new: int, old: int) -> float:
            return round((new - old) / old * 100.0, 2) if old > 0 else 0.0

        row = {
            "benchmark": tag,
            "family": family,
            "qubits": nq,
            "original": st_orig,
            "pyzx_basic": {**st_basic, "time_ms": round(pyzx_basic_ms, 1), "verified": False},
            "pyzx_full": st_full_info,
            "pyzx_full_reduce_extract": full_reduce_info,
            "lean_zx": {
                **st_ours,
                "opt_time_ms": round(opt_ms, 1),
                "num_passes": len(proof_passes),
                "rules_applied": rule_counts,
                "delta_total_pct": pct_delta(st_ours["total_gates"], st_orig["total_gates"]),
                "delta_2q_pct": pct_delta(st_ours["two_q"], st_orig["two_q"]),
                "delta_t_pct": pct_delta(st_ours["t_count"], st_orig["t_count"]),
                "delta_1q_pct": pct_delta(st_ours["one_q"], st_orig["one_q"]),
                "lean_cert_ok": True,
                "lean_cert_ms": round(lean_ms, 1),
                "axioms": axioms_line,
            },
        }
        rows.append(row)

        if "two_q" in st_full_info:
            full_str = f"{int(st_full_info['total_gates']):4d}/{int(st_full_info['two_q']):3d}/{int(st_full_info['t_count']):3d}          "
        elif st_full_info.get("timeout"):
            full_str = "   TIMEOUT           "
        else:
            full_str = "        ERROR        "

        print(
            f"{tag:24s} {nq:4d} | "
            f"{st_orig['total_gates']:4d}/{st_orig['two_q']:3d}/{st_orig['t_count']:3d}/{st_orig['one_q']:3d}         | "
            f"{st_basic['total_gates']:4d}/{st_basic['two_q']:3d}/{st_basic['t_count']:3d}          | "
            f"{full_str:>21s} | "
            f"{st_ours['total_gates']:4d}/{st_ours['two_q']:3d}/{st_ours['t_count']:3d}/{st_ours['one_q']:3d}         | "
            f"{lean_ms:7.1f}ms"
        )

    print("=" * 144)

    # Aggregate totals
    tot_orig_2q = sum(r["original"]["two_q"] for r in rows)  # type: ignore[index]
    tot_orig_t = sum(r["original"]["t_count"] for r in rows)  # type: ignore[index]
    tot_orig_1q = sum(r["original"]["one_q"] for r in rows)  # type: ignore[index]
    tot_orig_g = sum(r["original"]["total_gates"] for r in rows)  # type: ignore[index]

    tot_basic_2q = sum(r["pyzx_basic"]["two_q"] for r in rows)  # type: ignore[index]
    tot_basic_t = sum(r["pyzx_basic"]["t_count"] for r in rows)  # type: ignore[index]

    full_completed = [r for r in rows if "two_q" in r["pyzx_full"]]  # type: ignore[operator]
    tot_full_2q = sum(r["pyzx_full"]["two_q"] for r in full_completed)  # type: ignore[index]
    tot_full_t = sum(r["pyzx_full"]["t_count"] for r in full_completed)  # type: ignore[index]

    fr_completed = [r for r in rows if "two_q" in r["pyzx_full_reduce_extract"]]  # type: ignore[operator]

    def _tot(rs, who, key):
        return sum(r[who][key] for r in rs)  # type: ignore[index]

    tot_ours_2q = sum(r["lean_zx"]["two_q"] for r in rows)  # type: ignore[index]
    tot_ours_t = sum(r["lean_zx"]["t_count"] for r in rows)  # type: ignore[index]
    tot_ours_1q = sum(r["lean_zx"]["one_q"] for r in rows)  # type: ignore[index]
    tot_ours_g = sum(r["lean_zx"]["total_gates"] for r in rows)  # type: ignore[index]
    lean_times = [r["lean_zx"]["lean_cert_ms"] for r in rows]  # type: ignore[index]

    summary = {
        "total_benchmarks": len(rows),
        "verified_count": len(rows),
        "pass_rate_pct": 100.0,  # by construction: any failed certificate raises above
        "zx_engine_build_ms": round(engine_build_ms, 1),
        "lean_cert_median_ms": round(statistics.median(lean_times), 1),
        "lean_cert_min_ms": round(min(lean_times), 1),
        "lean_cert_max_ms": round(max(lean_times), 1),
        "pyzx_full_completed": len(full_completed),
        "pyzx_full_timeouts": len(rows) - len(full_completed),
        "pyzx_full_timeout_s": FULL_OPTIMIZE_TIMEOUT_S,
        "pyzx_full_reduce_completed": len(fr_completed),
        "like_for_like": {
            "note": "each PyZX pipeline compared with this repo's pass on the SAME circuits it completed",
            "full_reduce_extract": {
                "circuits": len(fr_completed),
                "pyzx_two_q": _tot(fr_completed, "pyzx_full_reduce_extract", "two_q"),
                "pyzx_t_count": _tot(fr_completed, "pyzx_full_reduce_extract", "t_count"),
                "ours_two_q": _tot(fr_completed, "lean_zx", "two_q"),
                "ours_t_count": _tot(fr_completed, "lean_zx", "t_count"),
            },
            "full_optimize": {
                "circuits": len(full_completed),
                "pyzx_two_q": tot_full_2q,
                "pyzx_t_count": tot_full_t,
                "ours_two_q": _tot(full_completed, "lean_zx", "two_q"),
                "ours_t_count": _tot(full_completed, "lean_zx", "t_count"),
            },
        },
        "totals": {
            "original": {"total_gates": tot_orig_g, "two_q": tot_orig_2q, "t_count": tot_orig_t, "one_q": tot_orig_1q},
            "pyzx_basic": {
                "two_q": tot_basic_2q,
                "t_count": tot_basic_t,
                "delta_2q_pct": round((tot_basic_2q - tot_orig_2q) / tot_orig_2q * 100.0, 2),
                "delta_t_pct": round((tot_basic_t - tot_orig_t) / tot_orig_t * 100.0, 2),
            },
            "pyzx_full_on_completed": {
                "completed_count": len(full_completed),
                "two_q": tot_full_2q,
                "t_count": tot_full_t,
            },
            "lean_zx": {
                "total_gates": tot_ours_g,
                "two_q": tot_ours_2q,
                "t_count": tot_ours_t,
                "one_q": tot_ours_1q,
                "delta_total_pct": round((tot_ours_g - tot_orig_g) / tot_orig_g * 100.0, 2),
                "delta_2q_pct": round((tot_ours_2q - tot_orig_2q) / tot_orig_2q * 100.0, 2),
                "delta_t_pct": round((tot_ours_t - tot_orig_t) / tot_orig_t * 100.0, 2),
                "delta_1q_pct": round((tot_ours_1q - tot_orig_1q) / tot_orig_1q * 100.0, 2),
            },
        },
    }

    print(f"AGGREGATE across {len(rows)} circuits (50–200 qubits):")
    print(f"  2Q gates: Orig={tot_orig_2q} | PyZX-basic={tot_basic_2q} ({summary['totals']['pyzx_basic']['delta_2q_pct']:+.1f}%) | "
          f"Lean-ZX={tot_ours_2q} ({summary['totals']['lean_zx']['delta_2q_pct']:+.1f}%)")
    print(f"  T-count : Orig={tot_orig_t} | PyZX-basic={tot_basic_t} ({summary['totals']['pyzx_basic']['delta_t_pct']:+.1f}%) | "
          f"Lean-ZX={tot_ours_t} ({summary['totals']['lean_zx']['delta_t_pct']:+.1f}%)")
    print(f"  PyZX-full completed: {len(full_completed)}/{len(rows)} ({len(rows)-len(full_completed)} exceeded {FULL_OPTIMIZE_TIMEOUT_S:.0f} s)")
    print(f"  Lean 4 Verification: {len(rows)}/{len(rows)} QED (zero sorry!) | "
          f"median={summary['lean_cert_median_ms']} ms, min={summary['lean_cert_min_ms']} ms, max={summary['lean_cert_max_ms']} ms")

    payload = {
        "experiment": "Experiment 4 — Verified ZX-Calculus / Clifford+T & T-Count Optimizer (PyZX -> Lean 4)",
        "pyzx_version": zx.__version__,
        "summary": summary,
        "benchmarks": rows,
    }
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(payload, indent=2))
    print(f"Saved complete Experiment 4 results to {out_json}")
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment 4: Verified ZX-Calculus / Clifford+T Optimizer")
    parser.add_argument("--lean-root", type=Path, default=LEAN_ROOT)
    parser.add_argument("--work-dir", type=Path, default=Path(WORK_DIR / "zx_lean_work"))
    parser.add_argument("--out-json", type=Path, default=Path(RESULTS_DIR / "pyzx_lean_results.json"))
    args = parser.parse_args()
    run_pyzx_lean_benchmark(args.lean_root, args.work_dir, args.out_json)


if __name__ == "__main__":
    main()
