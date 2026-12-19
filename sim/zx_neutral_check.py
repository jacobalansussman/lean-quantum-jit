#!/usr/bin/env python3
"""
sim/zx_neutral_check.py -- the peephole pass on circuits it was NOT written for.

`sim/pyzx_lean_verify.py` evaluates the repo's Clifford+T peephole pass on circuit
generators that live in the same file as the rewrite rules.  This script runs the same
pass on PyZX's own random generator (`pyzx.generate.CNOT_HAD_PHASE_circuit`) and compares
it with `pyzx.optimize.basic_optimization`.  No Lean certificate is emitted here; where
`--check` allows it, PyZX's `verify_equality` confirms the optimised circuit equals the
input exactly (no global-phase slack).

    python sim/zx_neutral_check.py            # a few seconds; writes results/zx_neutral_check.json
"""
from __future__ import annotations

import argparse
import json
import random
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import pyzx as zx  # noqa: E402

import pyzx_lean_verify as M  # noqa: E402
from _paths import RESULTS_DIR  # noqa: E402


def to_cgates(c: "zx.Circuit"):
    out = []
    for g in c.gates:
        n = g.name
        if n == "CNOT":
            out.append(M.CGate("CX", g.control, g.target))
        elif n == "CZ":
            out.append(M.CGate("CZ", g.control, g.target))
        elif n == "HAD":
            out.append(M.CGate("H", g.target))
        elif n in ("ZPhase", "T", "S", "Z"):
            k = int(Fraction(g.phase) * 4) % 8
            if k & 4:
                out.append(M.CGate("Z", g.target))
            if k & 2:
                out.append(M.CGate("S", g.target))
            if k & 1:
                out.append(M.CGate("T", g.target))
        else:
            raise ValueError(f"unexpected gate {n}")
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--json-out", default=str(RESULTS_DIR / "zx_neutral_check.json"))
    args = ap.parse_args()

    # (qubits, gates, seeds, exact-equality check with PyZX)
    configs = ((20, 300, range(6), True), (50, 600, range(4), False))
    rows = []
    for nq, depth, seeds, check in configs:
        for seed in seeds:
            random.seed(1000 * nq + seed)
            c0 = zx.generate.CNOT_HAD_PHASE_circuit(qubits=nq, depth=depth, p_had=0.2, p_t=0.2, clifford=False)
            circ = to_cgates(c0.to_basic_gates())
            st = M.circuit_stats(circ)
            c = M.cgates_to_pyzx(nq, circ)
            sb = M.pyzx_stats(zx.optimize.basic_optimization(c.to_basic_gates()))
            opt, _passes, _rc = M.optimize_with_lean_proof(circ)
            so = M.circuit_stats(opt)
            equal = bool(c.verify_equality(M.cgates_to_pyzx(nq, opt), up_to_global_phase=False)) if check else None
            if equal is False:
                raise RuntimeError(f"repo pass changed the circuit: n={nq} seed={seed}")
            rows.append({
                "qubits": nq, "gates": depth, "seed": seed,
                "original": {"two_q": st["two_q"], "t_count": st["t_count"]},
                "repo_pass": {"two_q": so["two_q"], "t_count": so["t_count"]},
                "pyzx_basic_optimization": {"two_q": sb["two_q"], "t_count": sb["t_count"]},
                "repo_output_equals_input": equal,
            })
            print(f"n={nq:3d} gates={depth} seed={seed}: orig 2Q/T={st['two_q']}/{st['t_count']} | "
                  f"repo pass {so['two_q']}/{so['t_count']} | PyZX basic_optimization {sb['two_q']}/{sb['t_count']} | "
                  f"repo==orig: {equal}", flush=True)

    def tot(who: str, key: str) -> int:
        return sum(r[who][key] for r in rows)

    summary = {
        who: {
            "two_q": tot(who, "two_q"),
            "t_count": tot(who, "t_count"),
            "delta_2q_pct": round(100.0 * (tot(who, "two_q") - tot("original", "two_q")) / tot("original", "two_q"), 1),
            "delta_t_pct": round(100.0 * (tot(who, "t_count") - tot("original", "t_count")) / tot("original", "t_count"), 1),
        }
        for who in ("original", "repo_pass", "pyzx_basic_optimization")
    }
    summary["repo_fewer_T_than_basic_optimization"] = sum(
        r["repo_pass"]["t_count"] < r["pyzx_basic_optimization"]["t_count"] for r in rows)
    summary["repo_more_T_than_basic_optimization"] = sum(
        r["repo_pass"]["t_count"] > r["pyzx_basic_optimization"]["t_count"] for r in rows)
    summary["repo_fewer_2q_than_basic_optimization"] = sum(
        r["repo_pass"]["two_q"] < r["pyzx_basic_optimization"]["two_q"] for r in rows)
    out = {
        "experiment": "Peephole pass vs PyZX basic_optimization on PyZX's CNOT_HAD_PHASE_circuit generator",
        "pyzx_version": zx.__version__,
        "note": "No Lean certificates in this check; equality verified with PyZX on the 20-qubit circuits only.",
        "summary": summary,
        "circuits": rows,
    }
    Path(args.json_out).write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(summary, indent=1))
    print(f"Saved {args.json_out}")


if __name__ == "__main__":
    main()
