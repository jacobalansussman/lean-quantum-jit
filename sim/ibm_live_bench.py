#!/usr/bin/env python3
"""Three-arm mirror benchmark on a reduced IBM coupling target.

Dry runs use a local calibration snapshot. Only --live submits to SamplerV2.
The bridge arm has a Lean certificate for its symbolic forward rewrite and
packed adjacency. Each arm reverses its own physical circuit. Echo success
therefore measures return to zero, independently of forward equivalence.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time
from collections import Counter
from dataclasses import asdict
from importlib.metadata import version
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

from qiskit import QuantumCircuit, qasm2, transpile
from qiskit.quantum_info import Statevector
from qiskit.transpiler import PassManager
from qiskit.transpiler.passes import Optimize1qGatesDecomposition
from qiskit_ibm_runtime import QiskitRuntimeService, SamplerV2
from qiskit_ibm_runtime.fake_provider import FakeSherbrooke, FakeTorino

# Reuse verified IR, re-synthesizer, target builder, and Lean 4 certificate emitter
sys.path.insert(0, str(Path(__file__).resolve().parent))
from _paths import LEAN_ROOT
from qiskit_drift_bench import (
    BackendModel,
    Edge,
    PGate,
    build_drifted_target,
    canon_edge,
    compile_verified_to_native,
    connected_bfs_nodes,
    emit_and_verify_lean_cert,
    evaluate_qiskit_circuit,
    find_2hop_pairs,
    is_subgraph_connected,
    pgates_to_qiskit,
    resynthesize_parametric,
)


def extract_model_from_backend(backend: object) -> BackendModel:
    """Extract live per-coupler 2Q and 1Q error rates from ANY Qiskit IBM backend
    (either a live `IBMBackend` or a `FakeBackendV2` like `FakeTorino`/`FakeSherbrooke`)."""
    t = backend.target  # type: ignore[attr-defined]
    op_names = set(backend.operation_names)  # type: ignore[attr-defined]
    if not op_names.intersection({"cz", "ecr"}):
        raise ValueError("This benchmark requires CZ or ECR")
    native_2q = "cz" if "cz" in op_names else "ecr"
    directed_edges: Set[Tuple[int, int]] = set()
    edge_errors: Dict[Edge, float] = {}

    for qa in t.qargs_for_operation_name(native_2q):
        u, v = int(qa[0]), int(qa[1])
        props = t[native_2q][qa]
        err = float(props.error) if (props is not None and props.error is not None) else 0.01
        if err >= 0.5:
            continue
        directed_edges.add((u, v))
        e = canon_edge(u, v)
        if e not in edge_errors or err < edge_errors[e]:
            edge_errors[e] = err

    oneq_errors: Dict[int, float] = {}
    for q in range(backend.num_qubits):  # type: ignore[attr-defined]
        props = t["sx"].get((q,)) if "sx" in t else None
        err = (
            float(props.error)
            if (props is not None and props.error is not None and props.error < 0.5)
            else 0.0003
        )
        oneq_errors[q] = err

    return BackendModel(
        name=backend.name,  # type: ignore[attr-defined]
        num_qubits=backend.num_qubits,  # type: ignore[attr-defined]
        native_2q=native_2q,
        undir_edges=sorted(edge_errors.keys()),
        edge_errors=edge_errors,
        oneq_errors=oneq_errors,
        directed_edges=directed_edges,
        raw_backend=backend,
    )


def detect_worst_couplers(
    model: BackendModel,
    active_nodes: Sequence[int],
    num_quarantine: int = 3,
) -> List[Tuple[Edge, float]]:
    """Detect the highest-error (high-error) couplers inside `active_nodes` whose
    quarantine preserves full connectivity of the active register."""
    node_set = set(active_nodes)
    active_edges = [
        (e, model.edge_errors[e]) for e in model.undir_edges if e[0] in node_set and e[1] in node_set
    ]
    # Sort descending by real calibration 2Q error rate
    active_edges.sort(key=lambda kv: kv[1], reverse=True)

    quarantined: List[Tuple[Edge, float]] = []
    live_set = set(model.undir_edges)
    for edge, err in active_edges:
        if len(quarantined) >= num_quarantine:
            break
        trial = live_set - {edge}
        if is_subgraph_connected(active_nodes, trial):
            live_set = trial
            quarantined.append((edge, err))
    return quarantined


def build_echo_payload_u(
    model: BackendModel,
    active_nodes: Sequence[int],
    quarantined_edges: Sequence[Edge],
    seed: int = 2026,
) -> List[PGate]:
    """Build a sparse payload on a subset of the register, including all removed edges."""
    node_set = set(active_nodes)
    dead_set = set(quarantined_edges)
    live_edges = set(model.undir_edges) - dead_set
    live_active = [
        e for e in model.undir_edges if e[0] in node_set and e[1] in node_set and e not in dead_set
    ]

    gates: List[PGate] = []
    ang_idx = 0

    def next_ang(base: float) -> Tuple[float, str]:
        nonlocal ang_idx
        sym = f"θ {ang_idx}"
        val = round(((base + 0.37 * ang_idx) % 2.8) + 0.15, 4)
        ang_idx += 1
        return val, sym

    # 1. Prepare up to 16 input wires
    for q in active_nodes[: min(16, len(active_nodes))]:
        gates.append(PGate("H", q))

    # 2. Live heavy-hex QAOA ZZ(θ) layer
    for u, v in live_active[: min(14, len(live_active))]:
        val, sym = next_ang(0.42)
        gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=val, angle_sym=sym), PGate("CX", u, v)])

    # 3. ZZ(θ) gadgets on the excluded edges
    for u, v in quarantined_edges:
        val, sym = next_ang(0.85)
        gates.extend([PGate("CX", u, v), PGate("RZ", v, angle=val, angle_sym=sym), PGate("CX", u, v)])

    # 4. Two-hop ZZ(θ) phase gadgets
    for a, _b, c in find_2hop_pairs(active_nodes, live_edges, 6, seed=seed):
        val, sym = next_ang(1.13)
        gates.extend([PGate("CX", a, c), PGate("RZ", c, angle=val, angle_sym=sym), PGate("CX", a, c)])

    # 5. Control-RZ commute + continuous angle fusion + native H-CX-H -> CZ fusion
    for u, v in live_active[14:18]:
        v1, s1 = next_ang(0.31)
        v2, s2 = next_ang(0.67)
        gates.extend(
            [
                PGate("RZ", u, angle=v1, angle_sym=s1),
                PGate("CX", u, v),
                PGate("RZ", u, angle=v2, angle_sym=s2),
            ]
        )
    for u, v in live_active[18:24]:
        gates.extend([PGate("H", v), PGate("CX", u, v), PGate("H", v)])

    return gates


def build_mirror_echo_circuit(
    qc_u_fwd: QuantumCircuit,
    qc_u_inv: QuantumCircuit,
    measured_qubits: Sequence[int],
) -> QuantumCircuit:
    """Assemble mirror/echo circuit `U_fwd · barrier · U_inv · measure(measured_qubits)`
    whose exact ideal output is `00...0` (barrier prevents compiler collapse)."""
    n = qc_u_fwd.num_qubits
    if qc_u_inv.num_qubits != n or len(set(measured_qubits)) != len(measured_qubits):
        raise ValueError("Inconsistent mirror dimensions or duplicate measurements")
    qc = QuantumCircuit(n, len(measured_qubits))
    qc.compose(qc_u_fwd, inplace=True)
    qc.barrier()
    qc.compose(qc_u_inv, inplace=True)
    qc.barrier()
    for c_idx, q_idx in enumerate(measured_qubits):
        qc.measure(q_idx, c_idx)
    return qc


def native_inverse(qc_native: QuantumCircuit, target) -> QuantumCircuit:
    """Exact inverse of an already-routed native circuit, re-expressed in the native basis.

    Reversing a routed circuit keeps every two-qubit gate on the coupler it was on, so no
    routing happens here and `U · U^-1` returns to |0...0> whatever final layout `U` has."""
    n = qc_native.num_qubits
    plain = QuantumCircuit(n)
    plain.compose(qc_native.inverse(), inplace=True)  # drop any stale transpile layout
    inv = transpile(
        plain,
        target=target,
        initial_layout=list(range(n)),
        optimization_level=0,
        routing_method="none",
        seed_transpiler=0,
    )
    inv = PassManager([Optimize1qGatesDecomposition(target=target)]).run(inv)

    def entanglers(circuit):
        return Counter(
            (inst.operation.name, tuple(circuit.find_bit(q).index for q in inst.qubits))
            for inst in circuit.data
            if len(inst.qubits) == 2
        )

    if entanglers(inv) != entanglers(qc_native):
        raise RuntimeError("Inverse changed the physical entanglers")
    return inv


def layout_record(circuit, logical_inputs, compact=False):
    """Map input wires to physical qubits in logical order, including idle inputs."""
    n = circuit.num_qubits
    if circuit.layout is None:
        if compact:
            raise ValueError("Missing free layout")
        initial = final = list(range(n))
    else:
        initial = circuit.layout.initial_index_layout(filter_ancillas=False)
        final = circuit.layout.final_index_layout(filter_ancillas=False)
    if sorted(initial) != list(range(n)) or sorted(final) != list(range(n)):
        raise ValueError("Incomplete physical layout")
    inputs = list(range(len(logical_inputs))) if compact else list(logical_inputs)
    measured = [initial[i] for i in inputs]
    if not compact and measured != list(logical_inputs):
        raise ValueError("Pinned layout moved input qubits")
    touched = sorted({circuit.find_bit(q).index for inst in circuit.data for q in inst.qubits})
    return dict(
        initial_index_layout=initial,
        final_index_layout=final,
        input_indices=inputs,
        measured_physical_by_clbit=measured,
        forward_touched=touched,
        unmeasured_touched=sorted(set(touched) - set(measured)),
    )


def summarize_counts(counts, shots, width):
    """Binomial Wilson interval and mean fraction of measured bits equal to one."""
    if (
        shots <= 0
        or width <= 0
        or sum(counts.values()) != shots
        or any(len(k) != width or set(k) - {"0", "1"} or v <= 0 for k, v in counts.items())
    ):
        raise ValueError("Sampler counts do not match the requested register or shots")
    hits = counts.get("0" * width, 0)
    p = hits / shots
    z = 1.959963984540054
    den = shots + z * z
    center = (hits + z * z / 2) / den
    half = z * math.sqrt(hits * (1 - p) + z * z / 4) / den
    return dict(
        zero_count=hits,
        shots=shots,
        p_zero=p,
        p_zero_ci95=[max(0.0, center - half), min(1.0, center + half)],
        per_qubit_bit_error=sum(k.count("1") * v for k, v in counts.items()) / (shots * width),
        unique_bitstrings=len(counts),
    )


def verify_small_mirror_echo_exact() -> float:
    """Numerically check `P(00000000) = 1.000000` on an 8-qubit mirror/echo circuit
    where ONLY `U` is optimized by `lean-quantum-jit` and `U†` is the unoptimized inverse."""
    n = 8
    live_errors: Dict[Edge, float] = {(i, i + 1): 0.004 for i in range(n - 1)}
    u_orig = [
        PGate("H", 0),
        PGate("H", 3),
        PGate("CX", 0, 2),
        PGate("RZ", 2, angle=0.61, angle_sym="θ0"),
        PGate("CX", 0, 2),
        PGate("CX", 2, 5),
        PGate("RZ", 5, angle=1.17, angle_sym="θ1"),
        PGate("CX", 2, 5),
        PGate("RZ", 5, angle=0.25, angle_sym="θ2"),
        PGate("CX", 5, 6),
        PGate("RZ", 5, angle=0.91, angle_sym="θ3"),
        PGate("H", 7),
        PGate("CX", 6, 7),
        PGate("H", 7),
    ]
    chunks = resynthesize_parametric(u_orig, n, live_errors)
    u_opt = [g for ch in chunks for g in ch.resynth]

    qc_opt = pgates_to_qiskit(n, u_opt)
    qc_inv = pgates_to_qiskit(n, u_orig).inverse()
    qc_mirror = QuantumCircuit(n)
    qc_mirror.compose(qc_opt, inplace=True)
    qc_mirror.barrier()
    qc_mirror.compose(qc_inv, inplace=True)

    sv = Statevector.from_instruction(qc_mirror)
    p_zero = float(abs(sv.data[0]) ** 2)
    if abs(p_zero - 1.0) >= 1e-12:
        raise RuntimeError(f"Small mirror failed: {p_zero}")
    return p_zero


def main() -> None:
    parser = argparse.ArgumentParser(description="IBM Quantum Live & Dry-Run Mirror/Echo Benchmark")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="Run against FakeTorino/FakeSherbrooke")
    mode.add_argument(
        "--live", action="store_true", help="Dispatch to real IBM Quantum hardware via SamplerV2"
    )
    parser.add_argument("--fake-backend", choices=["torino", "sherbrooke"], default="torino")
    parser.add_argument(
        "--backend", type=str, default="", help="Optional specific IBM backend name (e.g., ibm_fez)"
    )
    parser.add_argument(
        "--qubits", type=int, default=50, help="Active qubits in mirror/echo circuit (16..100)"
    )
    parser.add_argument(
        "--quarantine", type=int, default=3, help="Number of high-error couplers to dodge"
    )
    parser.add_argument("--shots", type=int, default=4096, help="Shots for --live SamplerV2 run")
    parser.add_argument("--lean-root", type=Path, default=LEAN_ROOT)
    parser.add_argument("--no-lean", action="store_true", help="Skip Lean 4 verification")
    parser.add_argument(
        "--out-json", type=Path, default=None, help="Optional JSON output path for hardware/dry-run log"
    )
    args = parser.parse_args()

    is_live = bool(args.live)
    if not 16 <= args.qubits <= 100 or args.shots <= 0 or args.quarantine < 0:
        parser.error("Invalid register width, shots or quarantine count")
    if is_live and args.no_lean:
        parser.error("Live runs require a checked certificate")
    n_active = args.qubits

    # 1. Numerical statevector sanity check of mirror/echo invariant (P(0...0) = 1.0)
    p0_small = verify_small_mirror_echo_exact()
    print(f"[Mirror Sanity Check] 8-qubit U_opt · U† Statevector P(00000000) = {p0_small:.12f}")

    # 2. Load backend (live IBM QPU or offline FakeTorino/FakeSherbrooke)
    if is_live:
        token = os.environ.get("IBM_QUANTUM_TOKEN")
        instance = os.environ.get("IBM_QUANTUM_INSTANCE")
        if not token:
            raise SystemExit("ERROR: Set IBM_QUANTUM_TOKEN environment variable for --live mode.")
        service = QiskitRuntimeService(
            channel="ibm_quantum_platform",
            token=token,
            instance=instance,
        )
        if args.backend:
            backend = service.backend(args.backend)
            print(f"[LIVE IBM QPU] Selected requested backend: {backend.name} ({backend.num_qubits}q)")
        else:
            backend = service.least_busy(operational=True, simulator=False, min_num_qubits=n_active)
            print(
                f"[LIVE IBM QPU] Selected least-busy operational backend: {backend.name} ({backend.num_qubits}q)"
            )
    else:
        backend = FakeTorino() if args.fake_backend == "torino" else FakeSherbrooke()
        print(f"[DRY-RUN] Loaded recorded IBM calibration model: {backend.name} ({backend.num_qubits}q)")

    model = extract_model_from_backend(backend)
    active_nodes = connected_bfs_nodes(model.num_qubits, model.undir_edges, n_active, start=0)
    if len(active_nodes) != n_active:
        raise ValueError("Requested register is not connected")
    worst = detect_worst_couplers(model, active_nodes, num_quarantine=args.quarantine)
    quarantined_edges = [e for e, _ in worst]
    live_edges = set(model.undir_edges) - set(quarantined_edges)
    live_errors = {e: model.edge_errors[e] for e in live_edges}

    print(
        f"[Calibration] Active register: {len(active_nodes)} qubits | Native 2Q gate: {model.native_2q}"
    )
    print(f"[Calibration] Quarantined worst {len(worst)} couplers:")
    for (u, v), err in worst:
        print(f"    coupler ({u:3d}, {v:3d}) -> calibrated 2Q error = {err * 100:.3f}%")

    # 3. Build payload U, run lean-quantum-jit verified re-synthesis, emit & verify Lean 4 cert
    u_orig_gates = build_echo_payload_u(model, active_nodes, quarantined_edges)
    chunks = resynthesize_parametric(u_orig_gates, model.num_qubits, live_errors)
    u_opt_gates = [g for ch in chunks for g in ch.resynth]

    if [g for ch in chunks for g in ch.orig] != u_orig_gates:
        raise ValueError("Certificate input differs from the payload")
    lean_ms = None
    if not args.no_lean:
        ok, lean_ms, err = emit_and_verify_lean_cert(
            args.lean_root,
            f"live_{model.name}_{n_active}q",
            model.num_qubits,
            sorted(live_edges),
            chunks,
        )
        if not ok:
            raise RuntimeError(f"Lean 4 certificate verification failed:\n{err}")
        print(
            f"[Lean 4 Certificate] VERIFIED ({model.num_qubits}q symbolic rewrite and packed adjacency) in {lean_ms:.1f} ms"
        )

    # 4. Compile forward U arms + exact per-arm inverses onto drifted Target
    drifted_target, _ = build_drifted_target(model, live_edges)
    qc_u_orig = pgates_to_qiskit(model.num_qubits, u_orig_gates)
    qc_u_jit = compile_verified_to_native(model.num_qubits, u_opt_gates, drifted_target, model.native_2q)
    qc_u_o3 = transpile(
        qc_u_orig,
        target=drifted_target,
        initial_layout=list(range(model.num_qubits)),
        optimization_level=3,
        seed_transpiler=42,
    )

    # Qiskit O3 chooses its placement on the same reduced target.
    active_map = {q: idx for idx, q in enumerate(active_nodes)}
    compact_gates = [
        PGate(
            g.kind,
            active_map[g.q1],
            active_map[g.q2] if g.q2 is not None else None,
            g.angle,
            g.angle_sym,
        )
        for g in u_orig_gates
    ]
    qc_u_compact = pgates_to_qiskit(len(active_nodes), compact_gates)
    qc_u_o3_free = transpile(
        qc_u_compact,
        target=drifted_target,
        optimization_level=3,
        seed_transpiler=42,
    )
    arms = {"lean_quantum_jit": qc_u_jit, "qiskit_o3_pinned": qc_u_o3, "qiskit_o3_free": qc_u_o3_free}
    layouts, mirrors, forward_metrics, mirror_metrics = {}, {}, {}, {}
    for name, fwd in arms.items():
        layout = layout_record(fwd, active_nodes, compact=name == "qiskit_o3_free")
        layouts[name] = layout
        measured = layout["measured_physical_by_clbit"]
        inv = native_inverse(fwd, drifted_target)
        mirror = build_mirror_echo_circuit(fwd, inv, measured)
        mirrors[name] = mirror
        for circuit, metrics in [(fwd, forward_metrics), (mirror, mirror_metrics)]:
            stats = evaluate_qiskit_circuit(circuit, model, live_edges)
            if stats["dead_touches"]:
                raise RuntimeError(f"Forbidden coupler in {name}")
            for inst in circuit.data:
                if inst.operation.name == "barrier":
                    continue
                qargs = tuple(circuit.find_bit(q).index for q in inst.qubits)
                if not backend.target.instruction_supported(
                    inst.operation.name, qargs, parameters=inst.operation.params
                ):
                    raise RuntimeError(f"Unsupported {inst.operation.name} on {qargs}")
            metrics[name] = stats
        if (
            mirror.num_clbits != n_active
            or mirror_metrics[name]["two_q"] != 2 * forward_metrics[name]["two_q"]
        ):
            raise RuntimeError("Unexpected mirror width or entangler count")
        print(name, "mirror metrics", mirror_metrics[name])

    record: Dict[str, object] = {
        "mode": "live" if is_live else "dry_run",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "backend": model.name,
        "backend_num_qubits": model.num_qubits,
        "native_2q": model.native_2q,
        "active_qubits": len(active_nodes),
        "quarantined_couplers": [{"edge": list(e), "calibrated_2q_error": err} for e, err in worst],
        "mirror_sanity_8q_p0": p0_small,
        "lean_verify_ms": round(lean_ms, 2) if lean_ms is not None else None,
        "shots": args.shots if is_live else 0,
        "versions": {k: version(k) for k in ("qiskit", "qiskit-ibm-runtime")},
        "active_nodes": active_nodes,
        "payload": [asdict(g) for g in u_orig_gates],
        "rewritten": [asdict(g) for g in u_opt_gates],
        "live_edge_errors": [[u, v, live_errors[(u, v)]] for u, v in sorted(live_edges)],
        "oneq_errors": model.oneq_errors,
        "layouts": layouts,
        "mirror_qasm2": {name: qasm2.dumps(circuit) for name, circuit in mirrors.items()},
        "forward": forward_metrics,
        "mirror": mirror_metrics,
    }

    if is_live:
        job = SamplerV2(mode=backend).run(list(mirrors.values()), shots=args.shots)
        record["job_id"] = job.job_id()
        print("Submitted", job.job_id(), flush=True)
        result = job.result()
        if len(result) != len(mirrors):
            raise RuntimeError("Unexpected number of Sampler results")
        raw = {name: pub.data.c.get_counts() for name, pub in zip(mirrors, result)}
        record["counts"] = raw
        record["hardware_results"] = {
            name: summarize_counts(counts, args.shots, n_active) for name, counts in raw.items()
        }
        print(record["hardware_results"])
    else:
        print("Dry run only. The fidelity field is a gate-error product.")

    if args.out_json is not None:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(record, indent=2) + "\n")
        print(f"Saved JSON report -> {args.out_json}")


if __name__ == "__main__":
    main()
