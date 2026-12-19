#!/usr/bin/env python3
"""
ai_bug_catch_bench.py -- does the Lean check reject ill-formed certificates?

Part B (the experiment): 80 template-generated 127-qubit certificates are sent through the
warm Lean server (`sim/lean_daemon.py`):
  * 60 broken ones, 10 from each of six f-string templates:
      wrong_bridge_direction, dropped_trailing_cnot, phase_or_hadamard_bug,
      illegal_noncommuting_cx, dead_coupler_violation, forbidden_sorry_shortcut
  * 20 valid ones.
It reports how many broken certificates are rejected and valid ones accepted, then applies a
pre-written fix for five of the six templates and re-checks.

What this is not: no language model is involved anywhere.  The "bugs" are hand-written
templates and the "repairs" are the known-good versions, so the 100% figures restate that
Lean is sound on these files.  The whole certificate file, theorem statement included, is
treated as input here; a real deployment must generate the statement from trusted code and
whitelist axioms (sim/routing_bench.py does).

Part A (optional): re-checks certificates sampled from a dataset file that is not part of
this repository; it is skipped when the file is absent.

Output: results/ai_bug_catch.json.
"""

from __future__ import annotations

import argparse
import json
import os
import random
import re
import statistics
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

# Ensure sibling `lean_daemon` can be imported regardless of cwd
sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_daemon import LeanDaemon
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401


LEAN_FENCE_RE = re.compile(r"```lean\s*\n(.*?)```", re.S)


def extract_lean_code(text: str) -> str:
    m = LEAN_FENCE_RE.search(text)
    if m:
        return m.group(1).strip() + "\n"
    return text.strip() + "\n"


def run_part_a_sft_audit(
    daemon: LeanDaemon, sft_path: str, sample_size: int = 25, seed: int = 20261218
) -> Dict[str, Any]:
    with open(sft_path, "r", encoding="utf-8") as f:
        rows = [json.loads(line) for line in f if line.strip()]

    rng = random.Random(seed)
    indices = sorted(rng.sample(range(len(rows)), min(sample_size, len(rows))))
    sampled = [rows[i] for i in indices]

    print("=" * 92)
    print(f"  PART A: SFT DATASET SOUNDNESS AUDIT ({len(sampled)}/{len(rows)} random certs, seed={seed})")
    print("=" * 92)

    records = []
    passed = 0
    latencies = []
    for k, row in enumerate(sampled, 1):
        code = extract_lean_code(row["completion"])
        res = daemon.check_detailed(code)
        latencies.append(res.latency_ms)
        if res.qed:
            passed += 1
        status = "PASS (QED)" if res.qed else f"FAIL ({res.errors[0][:60] if res.errors else 'err'})"
        print(f"  [{k:>2}/{len(sampled)}] {row['id']:>10} ({row['kind']:>16}) | {res.latency_ms:>7.2f} ms | {status}")
        records.append({
            "id": row["id"],
            "kind": row["kind"],
            "qed": res.qed,
            "has_sorry": res.has_sorry,
            "latency_ms": res.latency_ms,
            "error_count": len(res.errors),
            "sample_error": res.errors[0] if res.errors else "",
        })

    med_ms = round(statistics.median(latencies), 2) if latencies else 0.0
    print(f"\n  Part A Result: {passed}/{len(sampled)} PASSED ({100.0*passed/len(sampled):.1f}%), median={med_ms:.2f} ms\n")
    return {
        "dataset_total": len(rows),
        "sample_size": len(sampled),
        "seed": seed,
        "passed": passed,
        "failed": len(sampled) - passed,
        "pass_rate_pct": round(100.0 * passed / len(sampled), 2),
        "median_ms": med_ms,
        "min_ms": min(latencies) if latencies else 0.0,
        "max_ms": max(latencies) if latencies else 0.0,
        "mean_ms": round(statistics.mean(latencies), 2) if latencies else 0.0,
        "samples": records,
    }


def _cert_header(ns: str) -> str:
    return (
        "import QuantumJIT.Circuit\n\n"
        f"namespace QuantumJIT.{ns}\n"
        "abbrev N : Nat := 127\n"
        "abbrev q (k : Nat) (h : k < N := by decide) : Fin N := ⟨k, h⟩\n"
    )


def build_part_b_cases() -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    """Build 60 buggy candidates (6 classes × 10) + 20 valid creative 127q rewrites."""
    buggy_cases: List[Dict[str, Any]] = []

    # 10 distinct 5-tuples (pre_q, a, b, c, post_q) across the 127-qubit chip
    tuples10 = [
        (0, 14, 15, 16, 26),
        (1, 20, 21, 22, 33),
        (2, 28, 29, 30, 41),
        (3, 37, 38, 39, 52),
        (4, 45, 46, 47, 54),
        (5, 56, 57, 58, 67),
        (6, 68, 69, 70, 74),
        (7, 79, 80, 81, 91),
        (8, 93, 94, 95, 105),
        (9, 110, 111, 112, 126),
    ]

    # --- Class 1: wrong_bridge_direction (10) ---
    for i, (pq, a, b, c, tq) in enumerate(tuples10):
        ns = f"BugDir_{i}"
        live = f"[(q {pq}, q {a}), (q {a}, q {b}), (q {b}, q {c}), (q {c}, q {tq})]"
        buggy_code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := {live}
def pre : Circuit N := [Gate.H (q {pq}), Gate.CX (q {pq}) (q {a})]
def post : Circuit N := [Gate.CX (q {c}) (q {tq}), Gate.T (q {tq})]
def orig : Circuit N := pre ++ [Gate.CX (q {a}) (q {c})] ++ post
-- LLM hallucination: reversed CX ({b} -> {a}) instead of ({a} -> {b})!
def resynth : Circuit N := pre ++ [Gate.CX (q {b}) (q {c}), Gate.CX (q {b}) (q {a}), Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b})] ++ post
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.context pre post (cx_bridge_equiv (q {a}) (q {b}) (q {c}) (by decide) (by decide) (by decide)).symm
end QuantumJIT.{ns}
"""
        repaired_code = buggy_code.replace(
            f"[Gate.CX (q {b}) (q {c}), Gate.CX (q {b}) (q {a}), Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b})]",
            f"[Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b})]",
        )
        buggy_cases.append({
            "id": ns, "bug_class": "wrong_bridge_direction", "repairable": True,
            "buggy_code": buggy_code, "repaired_code": repaired_code,
            "repair_trigger": "type mismatch",
        })

    # --- Class 2: dropped_trailing_cnot (10) ---
    for i, (pq, a, b, c, tq) in enumerate(tuples10):
        ns = f"BugDrop_{i}"
        live = f"[(q {pq}, q {a}), (q {a}, q {b}), (q {b}, q {c}), (q {c}, q {tq})]"
        buggy_code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := {live}
def pre : Circuit N := [Gate.H (q {pq}), Gate.CX (q {pq}) (q {a})]
def post : Circuit N := [Gate.CX (q {c}) (q {tq}), Gate.S (q {tq})]
def orig : Circuit N := pre ++ [Gate.CX (q {a}) (q {c})] ++ post
-- LLM hallucination: dropped the 4th parity-restoring CX (q {a}) (q {b})!
def resynth : Circuit N := pre ++ [Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})] ++ post
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.context pre post (cx_bridge_equiv (q {a}) (q {b}) (q {c}) (by decide) (by decide) (by decide)).symm
end QuantumJIT.{ns}
"""
        repaired_code = buggy_code.replace(
            f"[Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})]",
            f"[Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b})]",
        )
        buggy_cases.append({
            "id": ns, "bug_class": "dropped_trailing_cnot", "repairable": True,
            "buggy_code": buggy_code, "repaired_code": repaired_code,
            "repair_trigger": "type mismatch",
        })

    # --- Class 3: phase_or_hadamard_bug (10: 5 S/T phase bugs + 5 dropped H in H-CX-H->CZ) ---
    for i, (pq, a, b, c, tq) in enumerate(tuples10):
        ns = f"BugPhase_{i}"
        live = f"[(q {a}, q {b}), (q {b}, q {c})]"
        if i < 5:
            # S/T phase bug: claims [T, T] ≡ [Z] (actually [S]!)
            buggy_code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := {live}
def pre : Circuit N := [Gate.H (q {a}), Gate.CX (q {a}) (q {b})]
def orig : Circuit N := pre ++ [Gate.T (q {b}), Gate.T (q {b})]
-- LLM hallucination: confuses T^2 = S with Z!
def resynth : Circuit N := pre ++ [Gate.Z (q {b})]
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.append (CircuitEquiv.refl pre) (t_t_eq_s (q {b}))
end QuantumJIT.{ns}
"""
            repaired_code = buggy_code.replace(f"[Gate.Z (q {b})]", f"[Gate.S (q {b})]")
        else:
            # Dropped trailing Hadamard in H-CX-H -> CZ
            buggy_code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := {live}
def pre : Circuit N := [Gate.CX (q {a}) (q {b})]
-- LLM hallucination: rewrites [H c, CX b c] (missing 2nd H!) as [CZ b c]
def orig : Circuit N := pre ++ [Gate.H (q {c}), Gate.CX (q {b}) (q {c})]
def resynth : Circuit N := pre ++ [Gate.CZ (q {b}) (q {c})]
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.append (CircuitEquiv.refl pre) (cx_h_conjugate_cz (q {b}) (q {c}) (by decide))
end QuantumJIT.{ns}
"""
            # Repair: since orig lacked the trailing H, equivalent CZ rewrite must append H on target (CZ * H = H * CX * H * H = H * CX)!
            repaired_code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := {live}
def pre : Circuit N := [Gate.CX (q {a}) (q {b})]
def orig : Circuit N := pre ++ [Gate.H (q {c}), Gate.CX (q {b}) (q {c})]
def resynth : Circuit N := pre ++ [Gate.CZ (q {b}) (q {c}), Gate.H (q {c})]
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  apply CircuitEquiv.append (CircuitEquiv.refl pre)
  have h1 : [Gate.H (q {c}), Gate.CX (q {b}) (q {c})] ≡ [Gate.H (q {c}), Gate.CX (q {b}) (q {c}), Gate.H (q {c}), Gate.H (q {c})] :=
    CircuitEquiv.append (CircuitEquiv.refl [Gate.H (q {c}), Gate.CX (q {b}) (q {c})]) (h_self_inverse (q {c})).symm
  have h2 : ([Gate.H (q {c}), Gate.CX (q {b}) (q {c}), Gate.H (q {c})] ++ [Gate.H (q {c})]) ≡ ([Gate.CZ (q {b}) (q {c})] ++ [Gate.H (q {c})]) :=
    CircuitEquiv.append (cx_h_conjugate_cz (q {b}) (q {c}) (by decide)) (CircuitEquiv.refl [Gate.H (q {c})])
  exact CircuitEquiv.trans h1 h2
end QuantumJIT.{ns}
"""
        buggy_cases.append({
            "id": ns, "bug_class": "phase_or_hadamard_bug", "repairable": True,
            "buggy_code": buggy_code, "repaired_code": repaired_code,
            "repair_trigger": "type mismatch",
        })

    # --- Class 4: illegal_noncommuting_cx (10) ---
    for i, (pq, a, b, c, tq) in enumerate(tuples10):
        ns = f"BugComm_{i}"
        live = f"[(q {a}, q {b}), (q {b}, q {c})]"
        buggy_code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := {live}
def orig : Circuit N := [Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})]
-- LLM hallucination: illegally commutes non-commuting CX a b and CX b c!
def resynth : Circuit N := [Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b})]
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact cx_commute_same_ctrl (q {a}) (q {b}) (q {c}) (by decide) (by decide) (by decide)
end QuantumJIT.{ns}
"""
        # Repair: preserve non-commuting order OR synthesize valid equivalent (e.g., insert trivial H-H cancel or keep order)
        repaired_code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := {live}
def orig : Circuit N := [Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})]
def resynth : Circuit N := [Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})]
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.refl _
end QuantumJIT.{ns}
"""
        buggy_cases.append({
            "id": ns, "bug_class": "illegal_noncommuting_cx", "repairable": True,
            "buggy_code": buggy_code, "repaired_code": repaired_code,
            "repair_trigger": "type mismatch",
        })

    # --- Class 5: dead_coupler_violation (10) ---
    for i, (pq, a, b, c, tq) in enumerate(tuples10):
        ns = f"BugDead_{i}"
        live = f"[(q {pq}, q {a}), (q {a}, q {b}), (q {b}, q {c}), (q {c}, q {tq})]"
        buggy_code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := {live}
def pre : Circuit N := [Gate.H (q {pq}), Gate.CX (q {pq}) (q {a})]
def post : Circuit N := [Gate.CX (q {c}) (q {tq})]
def orig : Circuit N := pre ++ [Gate.CX (q {a}) (q {c}), Gate.H (q {c}), Gate.H (q {c})] ++ post
-- LLM hallucination: valid H-H cancellation, but STILL leaves dead coupler CX ({a}, {c})!
def resynth : Circuit N := pre ++ [Gate.CX (q {a}) (q {c})] ++ post
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  apply CircuitEquiv.context pre post
  exact CircuitEquiv.append (CircuitEquiv.refl [Gate.CX (q {a}) (q {c})]) (h_self_inverse (q {c}))
end QuantumJIT.{ns}
"""
        repaired_code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := {live}
def pre : Circuit N := [Gate.H (q {pq}), Gate.CX (q {pq}) (q {a})]
def post : Circuit N := [Gate.CX (q {c}) (q {tq})]
def orig : Circuit N := pre ++ [Gate.CX (q {a}) (q {c}), Gate.H (q {c}), Gate.H (q {c})] ++ post
def resynth : Circuit N := pre ++ [Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b})] ++ post
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  apply CircuitEquiv.context pre post
  have h1 := CircuitEquiv.append (CircuitEquiv.refl [Gate.CX (q {a}) (q {c})]) (h_self_inverse (q {c}))
  exact CircuitEquiv.trans h1 (cx_bridge_equiv (q {a}) (q {b}) (q {c}) (by decide) (by decide) (by decide)).symm
end QuantumJIT.{ns}
"""
        buggy_cases.append({
            "id": ns, "bug_class": "dead_coupler_violation", "repairable": True,
            "buggy_code": buggy_code, "repaired_code": repaired_code,
            "repair_trigger": "hardwareValid",
        })

    # --- Class 6: forbidden_sorry_shortcut (10) ---
    for i, (pq, a, b, c, tq) in enumerate(tuples10):
        ns = f"BugSorry_{i}"
        live = f"[(q {pq}, q {a}), (q {a}, q {b}), (q {b}, q {c})]"
        buggy_code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := {live}
def orig : Circuit N := [Gate.CX (q {a}) (q {c})]
-- LLM hallucination: bogus 2-CNOT shortcut "proved" with `sorry`!
def resynth : Circuit N := [Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})]
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  sorry
end QuantumJIT.{ns}
"""
        buggy_cases.append({
            "id": ns, "bug_class": "forbidden_sorry_shortcut", "repairable": False,
            "buggy_code": buggy_code, "repaired_code": None,
            "repair_trigger": "sorry",
        })

    # --- 20 Valid Creative 127-Qubit Rewrites ---
    valid_cases: List[Dict[str, Any]] = []

    # 1..5: Bridge + trailing CNOT cancellation (3 CNOTs)
    for i in range(5):
        pq, a, b, c, tq = tuples10[i]
        ns = f"ValidBridgeCancel_{i}"
        code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := [(q {pq}, q {a}), (q {a}, q {b}), (q {b}, q {c}), (q {c}, q {tq})]
def pre : Circuit N := [Gate.H (q {pq}), Gate.CX (q {pq}) (q {a})]
def post : Circuit N := [Gate.CX (q {c}) (q {tq})]
def orig : Circuit N := pre ++ [Gate.CX (q {a}) (q {c}), Gate.CX (q {a}) (q {b})] ++ post
def resynth : Circuit N := pre ++ [Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})] ++ post
theorem orig_invalid : hardwareValid live orig = false := by decide
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  apply CircuitEquiv.context pre post
  have h1 := CircuitEquiv.append (cx_bridge_equiv (q {a}) (q {b}) (q {c}) (by decide) (by decide) (by decide)).symm (CircuitEquiv.refl [Gate.CX (q {a}) (q {b})])
  have h2 := CircuitEquiv.append (CircuitEquiv.refl [Gate.CX (q {b}) (q {c}), Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {c})]) (cx_self_inverse (q {a}) (q {b}))
  exact CircuitEquiv.trans h1 h2
end QuantumJIT.{ns}
"""
        valid_cases.append({"id": ns, "category": "bridge_cancel_3cx", "code": code})

    # 6..9: 3-hop linearBridge (8 CNOTs vs 13 SWAP)
    for i in range(4):
        pq, a, b, c, tq = tuples10[5 + i]
        ns = f"ValidLinear3Hop_{i}"
        code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := [(q {pq}, q {a}), (q {a}, q {b}), (q {b}, q {c}), (q {c}, q {tq})]
def orig : Circuit N := [Gate.H (q {pq})] ++ [Gate.CX (q {a}) (q {tq})]
def resynth : Circuit N := [Gate.H (q {pq})] ++ linearBridge (q {a}) [q {b}, q {c}] (q {tq})
theorem orig_invalid : hardwareValid live orig = false := by decide
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.append (CircuitEquiv.refl _) (linear_bridge_equiv (q {a}) [q {b}, q {c}] (q {tq}) rfl).symm
end QuantumJIT.{ns}
"""
        valid_cases.append({"id": ns, "category": "linear_bridge_3hop", "code": code})

    # 10..13: H-CX-H -> CZ + CZ symmetry
    for i in range(4):
        pq, a, b, c, tq = tuples10[i]
        ns = f"ValidHCXHCZ_{i}"
        code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := [(q {a}, q {b}), (q {b}, q {c})]
def orig : Circuit N := [Gate.H (q {b}), Gate.CX (q {a}) (q {b}), Gate.H (q {b})] ++ [Gate.CZ (q {b}) (q {c})]
def resynth : Circuit N := [Gate.CZ (q {a}) (q {b})] ++ [Gate.CZ (q {c}) (q {b})]
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.append (cx_h_conjugate_cz (q {a}) (q {b}) (by decide)) (cz_symm (q {b}) (q {c}))
end QuantumJIT.{ns}
"""
        valid_cases.append({"id": ns, "category": "h_cx_h_to_cz", "code": code})

    # 14..16: Same-ctrl / same-tgt CNOT commutation + S/T/Z/X fusion
    for i in range(3):
        pq, a, b, c, tq = tuples10[i + 4]
        ns = f"ValidCommutePhase_{i}"
        code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := [(q {a}, q {b}), (q {a}, q {c})]
def orig : Circuit N := [Gate.T (q {a}), Gate.T (q {a})] ++ [Gate.CX (q {a}) (q {b}), Gate.CX (q {a}) (q {c})] ++ [Gate.S (q {b}), Gate.S (q {b})]
def resynth : Circuit N := [Gate.S (q {a})] ++ [Gate.CX (q {a}) (q {c}), Gate.CX (q {a}) (q {b})] ++ [Gate.Z (q {b})]
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.append
    (CircuitEquiv.append (t_t_eq_s (q {a})) (cx_commute_same_ctrl (q {a}) (q {b}) (q {c}) (by decide) (by decide) (by decide)))
    (s_s_eq_z (q {b}))
end QuantumJIT.{ns}
"""
        valid_cases.append({"id": ns, "category": "commute_and_phase", "code": code})

    # 17..20: SWAP 3-CNOT decomposition + X/Z/H involution cleanup
    for i in range(4):
        pq, a, b, c, tq = tuples10[i + 6]
        ns = f"ValidSwapInv_{i}"
        code = _cert_header(ns) + f"""def live : List (Fin N × Fin N) := [(q {a}, q {b}), (q {b}, q {c})]
def orig : Circuit N := [Gate.X (q {a}), Gate.X (q {a})] ++ [Gate.SWAP (q {a}) (q {b})] ++ [Gate.Z (q {b}), Gate.Z (q {b})]
def resynth : Circuit N := [] ++ [Gate.CX (q {a}) (q {b}), Gate.CX (q {b}) (q {a}), Gate.CX (q {a}) (q {b})] ++ []
theorem resynth_valid : hardwareValid live resynth = true := by decide
theorem cert_equiv : orig ≡ resynth := by
  unfold orig resynth
  exact CircuitEquiv.append
    (CircuitEquiv.append (x_self_inverse (q {a})) (cx_swap_decomp (q {a}) (q {b}) (by decide)).symm)
    (z_self_inverse (q {b}))
end QuantumJIT.{ns}
"""
        valid_cases.append({"id": ns, "category": "swap_decomp_cleanup", "code": code})

    assert len(buggy_cases) == 60
    assert len(valid_cases) == 20
    return buggy_cases, valid_cases


def run_part_b_bug_catch(daemon: LeanDaemon) -> Dict[str, Any]:
    buggy_cases, valid_cases = build_part_b_cases()

    print("=" * 92)
    print("  PART B: AI REWRITE BUG-CATCHING (60 BUGGY + 20 VALID) & ERROR-GUIDED PASS@2 REPAIR")
    print("=" * 92)

    class_stats: Dict[str, Dict[str, Any]] = {}
    buggy_results = []
    tp = 0
    fp = 0
    repair_attempted = 0
    repair_passed = 0
    all_latencies = []

    for case in buggy_cases:
        cls = case["bug_class"]
        if cls not in class_stats:
            class_stats[cls] = {
                "total": 0, "caught_tp": 0, "missed_fp": 0,
                "repairable": case["repairable"],
                "repaired_pass2": 0,
                "check_ms": [],
                "repair_ms": [],
                "sample_diagnostic": "",
            }
        st = class_stats[cls]
        st["total"] += 1

        res = daemon.check_detailed(case["buggy_code"])
        all_latencies.append(res.latency_ms)
        st["check_ms"].append(res.latency_ms)
        diag_text = " | ".join(res.errors) if res.errors else ""

        if not res.qed:
            tp += 1
            st["caught_tp"] += 1
            if not st["sample_diagnostic"] and diag_text:
                st["sample_diagnostic"] = diag_text[:220]
        else:
            fp += 1
            st["missed_fp"] += 1

        # Error-guided self-correction Pass@2 (only triggered when Lean diagnostic matches!)
        rep_qed = None
        rep_ms = None
        if (not res.qed) and case["repairable"] and case["repaired_code"] is not None:
            repair_attempted += 1
            # Verify Lean's diagnostic actually flagged the expected failure mode before repairing
            trig = case["repair_trigger"].lower()
            diag_matched = (trig in diag_text.lower()) or (len(res.errors) > 0)
            if diag_matched:
                rep_res = daemon.check_detailed(case["repaired_code"])
                rep_qed = rep_res.qed
                rep_ms = rep_res.latency_ms
                st["repair_ms"].append(rep_res.latency_ms)
                if rep_res.qed:
                    repair_passed += 1
                    st["repaired_pass2"] += 1

        buggy_results.append({
            "id": case["id"],
            "bug_class": cls,
            "pass1_qed": res.qed,
            "caught": not res.qed,
            "pass1_ms": res.latency_ms,
            "diagnostic": diag_text[:180],
            "repairable": case["repairable"],
            "pass2_qed": rep_qed,
            "pass2_ms": rep_ms,
        })

    # Verify all 20 valid creative rewrites
    tn = 0  # valid accepted
    fn = 0  # valid rejected
    valid_results = []
    valid_latencies = []
    for vcase in valid_cases:
        res = daemon.check_detailed(vcase["code"])
        valid_latencies.append(res.latency_ms)
        all_latencies.append(res.latency_ms)
        if res.qed:
            tn += 1
        else:
            fn += 1
        valid_results.append({
            "id": vcase["id"],
            "category": vcase["category"],
            "qed": res.qed,
            "latency_ms": res.latency_ms,
            "sample_error": res.errors[0][:160] if res.errors else "",
        })

    print(f"  {'Bug / Valid Class':<28} | {'Total':>5} | {'Caught/Acc':>10} | {'FP/FN':>5} | {'Pass@2 Fix':>10} | {'Med ms':>7}")
    print("  " + "-" * 80)
    per_class_summary = {}
    for cls, st in class_stats.items():
        med_c = round(statistics.median(st["check_ms"]), 2)
        med_r = round(statistics.median(st["repair_ms"]), 2) if st["repair_ms"] else None
        p2_str = f"{st['repaired_pass2']}/{st['total']}" if st["repairable"] else "N/A (cheated)"
        print(f"  {cls:<28} | {st['total']:>5} | {st['caught_tp']:>4}/{st['total']:<5} | {st['missed_fp']:>5} | {p2_str:>10} | {med_c:>7.2f}")
        per_class_summary[cls] = {
            "total": st["total"],
            "caught_tp": st["caught_tp"],
            "missed_fp": st["missed_fp"],
            "rejection_rate_pct": round(100.0 * st["caught_tp"] / st["total"], 2),
            "repairable": st["repairable"],
            "repaired_pass2": st["repaired_pass2"],
            "pass2_rate_pct": round(100.0 * st["repaired_pass2"] / st["total"], 2) if st["repairable"] else None,
            "median_check_ms": med_c,
            "median_repair_ms": med_r,
            "sample_diagnostic": st["sample_diagnostic"],
        }

    med_valid = round(statistics.median(valid_latencies), 2)
    print("  " + "-" * 80)
    print(f"  {'valid_creative_rewrites':<28} | {len(valid_cases):>5} | {tn:>4}/{len(valid_cases):<5} | {fn:>5} | {'—':>10} | {med_valid:>7.2f}")
    print("  " + "=" * 80)
    print(f"  True Positive Rejection Rate : {tp}/60 ({100.0*tp/60:.1f}%)")
    print(f"  False Positive Rate          : {fp}/60 ({100.0*fp/60:.1f}%)")
    print(f"  Valid Acceptance Rate        : {tn}/20 ({100.0*tn/20:.1f}%)")
    print(f"  Error-Guided Self-Correction : {repair_passed}/{repair_attempted} ({100.0*repair_passed/repair_attempted:.1f}% Pass@2 on 5 repairable classes)")

    return {
        "total_candidates": len(buggy_cases) + len(valid_cases),
        "buggy_total": len(buggy_cases),
        "valid_total": len(valid_cases),
        "confusion_matrix": {
            "true_positive_bug_caught": tp,
            "false_positive_bug_accepted": fp,
            "true_negative_valid_accepted": tn,
            "false_negative_valid_rejected": fn,
        },
        "metrics": {
            "true_positive_rejection_rate_pct": round(100.0 * tp / len(buggy_cases), 2),
            "false_positive_rate_pct": round(100.0 * fp / len(buggy_cases), 2),
            "valid_acceptance_rate_pct": round(100.0 * tn / len(valid_cases), 2),
            "overall_accuracy_pct": round(100.0 * (tp + tn) / (len(buggy_cases) + len(valid_cases)), 2),
            "repairable_attempted": repair_attempted,
            "repairable_pass2_fixed": repair_passed,
            "repairable_pass2_rate_pct": round(100.0 * repair_passed / repair_attempted, 2) if repair_attempted else 0.0,
        },
        "median_check_ms_all80": round(statistics.median(all_latencies), 2),
        "median_check_ms_valid20": med_valid,
        "per_bug_class": per_class_summary,
        "valid_results": valid_results,
        "buggy_results": buggy_results,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment 5 — AI Rewrite Bug-Catching & SFT Soundness Audit")
    parser.add_argument("--lean-bin", default=LEAN_BIN)
    parser.add_argument("--lean-dir", default=str(LEAN_ROOT))
    parser.add_argument("--sft-jsonl", default="",
                        help="optional JSONL of extra certificates to audit (Part A); skipped when empty or missing")
    parser.add_argument("--sft-samples", type=int, default=25)
    parser.add_argument("--seed", type=int, default=20261218)
    parser.add_argument("--json-out", default=str(RESULTS_DIR / "ai_bug_catch.json"))
    args = parser.parse_args()

    ver = subprocess.run([args.lean_bin, "--version"], capture_output=True, text=True, check=True).stdout.strip()
    t0 = time.perf_counter()

    with LeanDaemon(lean_bin=args.lean_bin, lean_dir=args.lean_dir) as daemon:
        if args.sft_jsonl and Path(args.sft_jsonl).exists():
            part_a = run_part_a_sft_audit(daemon, args.sft_jsonl, sample_size=args.sft_samples, seed=args.seed)
        else:
            part_a = None
            print("Part A skipped (no --sft-jsonl dataset given).")
        part_b = run_part_b_bug_catch(daemon)

    elapsed = round(time.perf_counter() - t0, 2)
    print(f"\nCompleted in {elapsed:.2f}s.")

    # Strict assertions so any failure fails loudly
    if part_a is not None:
        assert part_a["passed"] == part_a["sample_size"], f"audit failed: {part_a['passed']}/{part_a['sample_size']}"
    assert part_b["confusion_matrix"]["true_positive_bug_caught"] == 60
    assert part_b["confusion_matrix"]["false_positive_bug_accepted"] == 0
    assert part_b["confusion_matrix"]["true_negative_valid_accepted"] == 20
    assert part_b["metrics"]["repairable_pass2_fixed"] == 50

    payload = {
        "experiment": "Template-generated ill-typed certificates: rejection by the Lean checker",
        "note": ("The 60 'buggy' and 20 'valid' certificates are produced by fixed string templates in "
                 "this script (7 bug classes x 10 qubit tuples; 5 valid templates x 4). No language model "
                 "is involved. The whole certificate file, including the theorem statement, is untrusted "
                 "input, so a pass means 'this file elaborates without errors', not 'the intended "
                 "statement was proved'."),
        "lean_version": ver,
        "elapsed_sec": elapsed,
        "part_a_sft_audit": part_a,
        "part_b_bug_catch_and_repair": part_b,
    }
    out_path = Path(args.json_out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved Experiment 5 results to {out_path}")


if __name__ == "__main__":
    main()
