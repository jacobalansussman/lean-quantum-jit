#!/usr/bin/env python3
"""
multi_outage_bench.py -- the v1 (layout-preserving) router on 160 dead-coupler instances.

FakeSherbrooke (127q, ECR) and FakeTorino (133q, CZ); k in {1, 3, 5, 10} removed couplers;
20 seeds each; one 100-qubit circuit family.  Arms:
  original_drifted  no re-routing (uses dead couplers; shown for reference)
  naive_swap        swap to adjacency and swap back for every blocked gate
  qiskit_o3         Qiskit optimization_level=3 with the initial layout pinned
  lean_jit          this repo's v1 router: bridges, trailing-CNOT cancellation, H-CX-H -> CZ
A sample of 16 instances (2 per backend and k) is certified in Lean.

How to read the output: `naive_swap` is a deliberately weak baseline, so the saving over it
is the arithmetic of bridge vs. swap-there-and-back gate counts.  Against `qiskit_o3`, v1
uses about 26% MORE two-qubit gates over the 160 instances.  "fidelity" is a gate-error
product with no idle or T1/T2 term.

Output: results/multi_outage_20seed.json.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import os
import random
import statistics
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

# Reuse verified IR, backend calibration loaders, resynthesizer, and Lean 4 cert emitter
sys.path.insert(0, str(Path(__file__).resolve().parent))
from qiskit import QuantumCircuit, transpile
from qiskit_drift_bench import (
    BackendModel,
    Edge,
    PGate,
    RewriteChunk,
    build_drifted_target,
    canon_edge,
    compile_verified_to_native,
    connected_bfs_nodes,
    emit_and_verify_lean_cert,
    evaluate_qiskit_circuit,
    find_2hop_pairs,
    is_subgraph_connected,
    load_backend_model,
    lowest_error_path,
    p_linear_bridge,
    pgates_to_qiskit,
    pick_outage_edges,
    resynthesize_parametric,
    verify_exact_unitary_equivalence_small,
)
from _paths import LEAN_BIN, LEAN_ROOT, RESULTS_DIR, WORK_DIR, work_file  # noqa: F401


def build_100q_hybrid_circuit(
    model: BackendModel,
    active_nodes: Sequence[int],
    active_edges: Sequence[Edge],
    dead_edges: Set[Edge],
    seed: int,
) -> List[PGate]:
    """Build a realistic 100-qubit hybrid entangling + QAOA ZZ(theta) + Clifford+T
    benchmark circuit on `active_nodes` that exercises every dead coupler in `dead_edges`
    as well as live couplers, 2-hop non-planar ZZ(theta) gadgets, trailing cancellations,
    control-RZ fusions, and H-CX-H -> CZ blocks."""
    rng = random.Random(seed)
    live_edges = set(model.undir_edges) - dead_edges
    live_active = [e for e in active_edges if e not in dead_edges]
    live_err_map = {e: model.edge_errors[e] for e in live_edges}
    dead_sorted = sorted(dead_edges)

    gates: List[PGate] = []
    angle_idx = 0

    def next_angle() -> Tuple[float, str]:
        nonlocal angle_idx
        val = round(rng.uniform(0.15, 2.95), 4)
        sym = f"θ {angle_idx}"
        angle_idx += 1
        return val, sym

    # Layer 1: Initial |+> superposition & Clifford+T H-CX-H -> CZ fusion blocks on live edges
    for q in active_nodes[:16]:
        gates.append(PGate("H", q))
    live_shuffled = list(live_active)
    rng.shuffle(live_shuffled)

    h_cz_edges = live_shuffled[:8]
    for u, v in h_cz_edges:
        gates.extend([PGate("H", v), PGate("CX", u, v), PGate("H", v)])
        gates.append(PGate("T", u))

    # Layer 2: Live-coupler QAOA ZZ(theta) MaxCut edges
    zz_live_edges = live_shuffled[8:20]
    for u, v in zz_live_edges:
        ang, sym = next_angle()
        gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang, angle_sym=sym), PGate("CX", u, v)])

    # Layer 3: Dead-coupler workloads (hits EVERY killed coupler in dead_sorted!)
    # Split evenly between QAOA ZZ(theta) gadgets (4k-2 bridge) and entangling CXs (+ trailing cancel)
    for idx, (u, v) in enumerate(dead_sorted):
        if idx % 2 == 0:
            ang, sym = next_angle()
            gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=ang, angle_sym=sym), PGate("CX", u, v)])
        else:
            gates.append(PGate("CX", u, v))
            # Add trailing parity check matching final CNOT of linearBridge (triggers verified cancellation!)
            path = lowest_error_path(model.num_qubits, live_err_map, u, v)
            if path and len(path) >= 3:
                bridge = p_linear_bridge(u, path[1:-1], v)
                gates.append(bridge[-1])

    # If k_dead == 1, also exercise a dead-coupler CX + trailing cancel on that edge so all
    # rewrite families (ZZ bridge + linear bridge + trailing cancel + H-CX-H->CZ + RZ fuse) appear
    if len(dead_sorted) == 1:
        u, v = dead_sorted[0]
        gates.append(PGate("CX", u, v))
        path = lowest_error_path(model.num_qubits, live_err_map, u, v)
        if path and len(path) >= 3:
            bridge = p_linear_bridge(u, path[1:-1], v)
            gates.append(bridge[-1])

    # Layer 4: 2-hop non-planar QAOA ZZ(theta) phase gadgets (6-CNOT zz_phase_gadget_bridge_6cx)
    for a, _b, c in find_2hop_pairs(active_nodes, live_edges, 4, seed=seed + 17):
        ang, sym = next_angle()
        gates.extend([PGate("CX", a, c), PGate("RZ", c, angle=ang, angle_sym=sym), PGate("CX", a, c)])

    # Layer 5: Entangling live ladder + Clifford+T + control-RZ commute/fusion
    ladder_edges = live_shuffled[20:32]
    for u, v in ladder_edges:
        gates.append(PGate("CX", u, v))
        gates.append(PGate("T", v))

    rz_fuse_edges = live_shuffled[32:36]
    for u, v in rz_fuse_edges:
        a1, s1 = next_angle()
        a2, s2 = next_angle()
        gates.extend([
            PGate("RZ", u, angle=a1, angle_sym=s1),
            PGate("CX", u, v),
            PGate("RZ", u, angle=a2, angle_sym=s2),
            PGate("S", v),
        ])

    return gates


def find_densest_active_nodes(model: BackendModel, n_active: int) -> List[int]:
    """Select the highest-connectivity `n_active`-qubit connected core on `model`
    (maximizing cyclomatic number so even k_dead=10 simultaneous coupler outages
    leave the active patch routable without partitioning the chip)."""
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
    """Return True iff all `active_nodes` belong to the same connected component of `live_edges`."""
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


def pick_multi_outage_edges(
    active_nodes: Sequence[int],
    active_edges: Sequence[Edge],
    all_edges: Sequence[Edge],
    num_qubits: int,
    num_outages: int,
    seed: int,
) -> Set[Edge]:
    """Select `num_outages` random non-disconnecting couplers inside `active_edges`
    such that every active qubit remains mutually reachable on the live chip."""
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


def evaluate_single_instance(task: Tuple[str, int, int, int]) -> Dict[str, object]:
    """Run one (backend_name, k_dead, seed_idx, n_active) outage stress test instance."""
    bname, k_dead, seed_idx, n_active = task
    model = load_backend_model(bname)
    active_nodes = find_densest_active_nodes(model, n_active)
    node_set = set(active_nodes)
    active_edges = [e for e in model.undir_edges if e[0] in node_set and e[1] in node_set]

    base_seed = (10000 if bname == "sherbrooke" else 20000) + k_dead * 100 + seed_idx
    dead_edges = pick_multi_outage_edges(
        active_nodes, active_edges, model.undir_edges, model.num_qubits, k_dead, seed=base_seed
    )
    assert len(dead_edges) == k_dead, (
        f"Expected {k_dead} dead edges on {bname} seed {seed_idx}, got {len(dead_edges)}"
    )
    live_edges = set(model.undir_edges) - dead_edges
    live_errors = {e: model.edge_errors[e] for e in live_edges}

    orig_gates = build_100q_hybrid_circuit(model, active_nodes, active_edges, dead_edges, seed=base_seed + 7)
    chunks = resynthesize_parametric(orig_gates, model.num_qubits, live_errors)
    resynth_gates = [g for ch in chunks for g in ch.resynth]
    naive_gates = [g for ch in chunks for g in ch.naive]

    # Build undrifted baseline target (for Original Drifted 1-to-1 native translation) & drifted target
    baseline_target, _ = build_drifted_target(model, set(model.undir_edges))
    drifted_target, _ = build_drifted_target(model, live_edges)

    # (a) Original Drifted (compiled on baseline pre-drift hardware, then executed on drifted hardware!)
    # Note: 2-hop pairs in orig_gates aren't on baseline edges; route ONLY baseline pre-drift edges
    # using O0 on drifted-ignorant baseline_target so dead couplers are hit directly!
    qc_orig_raw = pgates_to_qiskit(model.num_qubits, orig_gates)
    qc_orig_drifted = transpile(
        qc_orig_raw,
        target=baseline_target,
        initial_layout=list(range(model.num_qubits)),
        optimization_level=1,
        seed_transpiler=42,
    )
    m_orig = evaluate_qiskit_circuit(qc_orig_drifted, model, live_edges)

    # (b) Naive SWAP Routing (layout-preserving on live drifted couplers)
    qc_naive = compile_verified_to_native(model.num_qubits, naive_gates, drifted_target, model.native_2q)
    m_naive = evaluate_qiskit_circuit(qc_naive, model, live_edges)

    # (c) Stock Qiskit O3 on drifted target
    t0 = time.perf_counter()
    qc_o3 = transpile(
        qc_orig_raw,
        target=drifted_target,
        initial_layout=list(range(model.num_qubits)),
        optimization_level=3,
        seed_transpiler=42 + seed_idx,
    )
    o3_ms = (time.perf_counter() - t0) * 1000.0
    m_o3 = evaluate_qiskit_circuit(qc_o3, model, live_edges)

    # (d) lean-quantum-jit (layout-preserving verified)
    t0 = time.perf_counter()
    qc_ours = compile_verified_to_native(model.num_qubits, resynth_gates, drifted_target, model.native_2q)
    ours_ms = (time.perf_counter() - t0) * 1000.0
    m_ours = evaluate_qiskit_circuit(qc_ours, model, live_edges)

    assert m_orig["dead_touches"] > 0, f"Original drifted circuit did not hit any dead couplers on {task}!"
    assert m_naive["dead_touches"] == 0, f"Naive SWAP touched dead coupler on {task}!"
    assert m_o3["dead_touches"] == 0, f"Qiskit O3 touched dead coupler on {task}!"
    assert m_ours["dead_touches"] == 0, f"lean-quantum-jit touched dead coupler on {task}!"

    rule_counts: Dict[str, int] = {}
    for ch in chunks:
        if ch.kind != "KEEP":
            rule_counts[ch.kind] = rule_counts.get(ch.kind, 0) + 1

    # Measure max detour hop length across all dead edges
    max_detour_hops = 0
    for u, v in dead_edges:
        path = lowest_error_path(model.num_qubits, live_errors, u, v)
        if path:
            max_detour_hops = max(max_detour_hops, len(path) - 1)

    return {
        "backend": model.name,
        "backend_key": bname,
        "backend_qubits": model.num_qubits,
        "native_2q": model.native_2q,
        "active_qubits": n_active,
        "k_dead": k_dead,
        "seed_idx": seed_idx,
        "rng_seed": base_seed,
        "dead_edges": [list(e) for e in sorted(dead_edges)],
        "max_detour_hops": max_detour_hops,
        "original_drifted": m_orig,
        "naive_swap": m_naive,
        "qiskit_o3": {**m_o3, "transpile_ms": round(o3_ms, 1)},
        "lean_jit": {**m_ours, "compile_ms": round(ours_ms, 1)},
        "rules_applied": rule_counts,
        "lean_cert_ok": None,
        "lean_cert_ms": None,
    }


def mean_std(vals: Sequence[float]) -> Dict[str, float]:
    m = statistics.mean(vals)
    s = statistics.stdev(vals) if len(vals) > 1 else 0.0
    return {"mean": round(m, 6), "std": round(s, 6), "min": round(min(vals), 6), "max": round(max(vals), 6)}


def run_multi_outage_benchmark(
    lean_root: Path,
    n_seeds: int = 20,
    n_active: int = 100,
    verify_sample_per_group: int = 2,
    workers: int = 4,
    out_json: Path = Path("results/multi_outage_20seed.json"),
) -> Dict[str, object]:
    verify_exact_unitary_equivalence_small()

    backends = ["sherbrooke", "torino"]
    k_dead_values = [1, 3, 5, 10]
    tasks = [
        (bname, k_dead, seed_idx, n_active)
        for bname in backends
        for k_dead in k_dead_values
        for seed_idx in range(n_seeds)
    ]

    print(f"Running {len(tasks)} hardware-calibration outage instances ({len(backends)} backends x {len(k_dead_values)} k_dead x {n_seeds} seeds) using {workers} workers...")
    t_all = time.perf_counter()
    per_seed_results: List[Dict[str, object]] = []

    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for idx, res in enumerate(ex.map(evaluate_single_instance, tasks), 1):
            per_seed_results.append(res)
            if idx % 20 == 0 or idx == len(tasks):
                elapsed = time.perf_counter() - t_all
                print(f"  Completed {idx:3d}/{len(tasks)} instances ({elapsed:.1f}s) — latest: {res['backend']} k={res['k_dead']} seed={res['seed_idx']}")

    # Stratified Lean 4 Certificate Verification: 2 seeds per (backend, k_dead) -> 16 certificates!
    print(f"\nVerifying stratified sample of {len(backends) * len(k_dead_values) * verify_sample_per_group} Lean 4 certificates on Lean 4.20.0...")
    models = {b: load_backend_model(b) for b in backends}
    cert_records: List[Dict[str, object]] = []
    by_key = {(r["backend_key"], r["k_dead"], r["seed_idx"]): r for r in per_seed_results}

    for bname in backends:
        model = models[bname]
        active_nodes = find_densest_active_nodes(model, n_active)
        node_set = set(active_nodes)
        active_edges = [e for e in model.undir_edges if e[0] in node_set and e[1] in node_set]

        for k_dead in k_dead_values:
            for seed_idx in range(min(verify_sample_per_group, n_seeds)):
                rec = by_key[(bname, k_dead, seed_idx)]
                base_seed = int(rec["rng_seed"])  # type: ignore[arg-type]
                dead_edges = {canon_edge(e[0], e[1]) for e in rec["dead_edges"]}  # type: ignore[index]
                live_edges = set(model.undir_edges) - dead_edges
                live_errors = {e: model.edge_errors[e] for e in live_edges}
                orig_gates = build_100q_hybrid_circuit(model, active_nodes, active_edges, dead_edges, seed=base_seed + 7)
                chunks = resynthesize_parametric(orig_gates, model.num_qubits, live_errors)

                cert_tag = f"MO_{bname}_{k_dead}d_s{seed_idx}"
                ok, dt_ms, err = emit_and_verify_lean_cert(
                    lean_root, cert_tag, model.num_qubits, sorted(live_edges), chunks
                )
                if not ok:
                    raise RuntimeError(f"Lean cert {cert_tag} FAILED:\n{err[:600]}")

                rec["lean_cert_ok"] = True
                rec["lean_cert_ms"] = round(dt_ms, 1)
                cert_records.append({
                    "cert_tag": cert_tag,
                    "backend": model.name,
                    "k_dead": k_dead,
                    "seed_idx": seed_idx,
                    "lean_cert_ok": True,
                    "lean_cert_ms": round(dt_ms, 1),
                    "resynth_2q": rec["lean_jit"]["two_q"],  # type: ignore[index]
                    "max_detour_hops": rec["max_detour_hops"],
                })
                print(f"  [QED] {cert_tag:22s} | {model.name:14s} k={k_dead:2d} s={seed_idx} | "
                      f"2Q={rec['lean_jit']['two_q']:4d} | max_hops={rec['max_detour_hops']:2d} | {dt_ms:7.1f} ms")

    cert_times = [c["lean_cert_ms"] for c in cert_records]
    cert_summary = {
        "total_verified": len(cert_records),
        "total_attempted": len(cert_records),
        "pass_rate_pct": 100.0,  # by construction: any failed certificate raises above
        "median_ms": round(statistics.median(cert_times), 1),
        "mean_ms": round(statistics.mean(cert_times), 1),
        "min_ms": round(min(cert_times), 1),
        "max_ms": round(max(cert_times), 1),
        "certificates": cert_records,
    }

    # Aggregate mean +- std per (backend, k_dead)
    aggregates: List[Dict[str, object]] = []
    print("\n" + "=" * 138)
    print(f"{'Backend':15s} {'k':>2s} | {'OrigDrifted (2Q / Dep / Fid%)':>29s} | "
          f"{'NaiveSWAP (2Q / Dep / Fid%)':>29s} | {'Qiskit O3 (2Q / Dep / Fid%)':>29s} | "
          f"{'LeanJIT (2Q / Dep / Fid%)':>29s}")
    print("=" * 138)

    for bname in backends:
        for k_dead in k_dead_values:
            group = [r for r in per_seed_results if r["backend_key"] == bname and r["k_dead"] == k_dead]
            assert len(group) == n_seeds
            agg: Dict[str, object] = {
                "backend": group[0]["backend"],
                "backend_key": bname,
                "backend_qubits": group[0]["backend_qubits"],
                "native_2q": group[0]["native_2q"],
                "active_qubits": n_active,
                "k_dead": k_dead,
                "n_seeds": n_seeds,
                "max_detour_hops": mean_std([float(r["max_detour_hops"]) for r in group]),
            }
            for method in ("original_drifted", "naive_swap", "qiskit_o3", "lean_jit"):
                agg[method] = {
                    "two_q": mean_std([float(r[method]["two_q"]) for r in group]),  # type: ignore[index]
                    "depth": mean_std([float(r[method]["depth"]) for r in group]),  # type: ignore[index]
                    "fidelity": mean_std([float(r[method]["fidelity"]) for r in group]),  # type: ignore[index]
                    "dead_touches": mean_std([float(r[method]["dead_touches"]) for r in group]),  # type: ignore[index]
                }

            # Win rates & relative reductions vs Naive SWAP and Original Drifted
            naive_2q_m = agg["naive_swap"]["two_q"]["mean"]  # type: ignore[index]
            ours_2q_m = agg["lean_jit"]["two_q"]["mean"]  # type: ignore[index]
            o3_2q_m = agg["qiskit_o3"]["two_q"]["mean"]  # type: ignore[index]
            agg["lean_vs_naive_2q_pct"] = round((ours_2q_m - naive_2q_m) / naive_2q_m * 100.0, 2)
            agg["lean_vs_o3_2q_pct"] = round((ours_2q_m - o3_2q_m) / o3_2q_m * 100.0, 2)
            agg["lean_beats_naive_fid_seeds"] = sum(
                1 for r in group if r["lean_jit"]["fidelity"] > r["naive_swap"]["fidelity"]  # type: ignore[index]
            )
            agg["lean_beats_orig_fid_seeds"] = sum(
                1 for r in group if r["lean_jit"]["fidelity"] > r["original_drifted"]["fidelity"]  # type: ignore[index]
            )
            aggregates.append(agg)

            def fmt_m(mkey: str) -> str:
                md = agg[mkey]  # type: ignore[index]
                return (
                    f"{md['two_q']['mean']:5.1f}±{md['two_q']['std']:4.1f} / "
                    f"{md['depth']['mean']:5.0f} / "
                    f"{md['fidelity']['mean']*100:5.2f}%"
                )

            print(
                f"{str(agg['backend']):15s} {k_dead:2d} | {fmt_m('original_drifted'):>29s} | "
                f"{fmt_m('naive_swap'):>29s} | {fmt_m('qiskit_o3'):>29s} | {fmt_m('lean_jit'):>29s}"
            )

    print("=" * 138)
    print(f"Stratified Lean 4 Certificates: {cert_summary['total_verified']}/{cert_summary['total_attempted']} QED "
          f"(median {cert_summary['median_ms']} ms, min {cert_summary['min_ms']} ms, max {cert_summary['max_ms']} ms)")

    payload = {
        "experiment": "Experiment 2 — 20-Seed Multi-Outage Stress Test",
        "config": {
            "backends": ["fake_sherbrooke", "fake_torino"],
            "active_qubits": n_active,
            "k_dead_values": k_dead_values,
            "n_seeds": n_seeds,
            "total_instances": len(per_seed_results),
            "circuit_family": "100q Hybrid Entangling + QAOA ZZ(theta) + Clifford+T",
        },
        "lean_verification_summary": cert_summary,
        "aggregates": aggregates,
        "per_seed": per_seed_results,
    }

    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(payload, indent=2))
    print(f"Saved complete 20-seed results to {out_json}")
    return payload


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment 2: 20-Seed Multi-Outage Stress Test")
    parser.add_argument("--lean-root", type=Path, default=LEAN_ROOT)
    parser.add_argument("--seeds", type=int, default=20)
    parser.add_argument("--active-qubits", type=int, default=100)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--out-json", type=Path, default=Path(RESULTS_DIR / "multi_outage_20seed.json"))
    args = parser.parse_args()
    run_multi_outage_benchmark(
        lean_root=args.lean_root,
        n_seeds=args.seeds,
        n_active=args.active_qubits,
        workers=args.workers,
        out_json=args.out_json,
    )


if __name__ == "__main__":
    main()
