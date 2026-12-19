"""Offline regressions. Run with python sim/test_ibm_live_bench.py."""

import json
import unittest
from pathlib import Path

from _paths import LEAN_ROOT
from ibm_live_bench import (
    BackendModel,
    build_drifted_target,
    build_mirror_echo_circuit,
    layout_record,
    native_inverse,
    summarize_counts,
)
from qiskit import QuantumCircuit, qasm2, transpile
from qiskit.quantum_info import Operator
from qiskit_drift_bench import (
    PGate,
    check_axiom_reports,
    emit_and_verify_lean_cert,
    resynthesize_parametric,
)
from scipy.stats import binomtest


def wire_segments(circuit, instructions):
    """Collect one-qubit products between consecutive CZs on each physical wire."""
    segments = [[] for _ in circuit.qubits]
    pending = [Operator(QuantumCircuit(1)) for _ in circuit.qubits]
    for inst in instructions:
        wires = [circuit.find_bit(q).index for q in inst.qubits]
        if inst.operation.name == "cz":
            for wire, other in (wires, wires[::-1]):
                segments[wire].append((other, pending[wire]))
                pending[wire] = Operator(QuantumCircuit(1))
        else:
            if len(wires) != 1:
                raise ValueError("Unexpected gate in CZ mirror")
            q = wires[0]
            pending[q] = pending[q].compose(Operator(inst.operation))
    for q, product in enumerate(pending):
        segments[q].append((None, product))
    return segments


class MirrorTests(unittest.TestCase):
    def test_physical_inverse(self):
        for gate in ("cz", "ecr"):
            edges = [(0, 1), (1, 2), (2, 3), (3, 4)]
            model = BackendModel(
                "line",
                5,
                gate,
                edges,
                dict.fromkeys(edges, 0.01),
                dict.fromkeys(range(5), 0.001),
                set(edges),
                None,
            )
            target, _ = build_drifted_target(model, set(edges))
            self.assertTrue(target.instruction_supported("rz", (1,), parameters=[0.62]))
            logical = QuantumCircuit(3)
            logical.h(0)
            logical.cx(0, 1)
            logical.rz(0.62, 1)
            logical.sx(0)
            fwd = transpile(
                logical,
                target=target,
                initial_layout=[4, 1, 0],
                optimization_level=0,
                seed_transpiler=42,
            )
            record = layout_record(fwd, [0, 1, 2], compact=True)
            self.assertEqual(record["measured_physical_by_clbit"], [4, 1, 0])
            self.assertTrue(record["unmeasured_touched"])
            self.assertNotEqual(record["initial_index_layout"], record["final_index_layout"])
            inv = native_inverse(fwd, target)
            echo = build_mirror_echo_circuit(fwd, inv, [4, 1, 0])
            # Compare operators in physical order, ignoring global phase.
            self.assertTrue(
                Operator(echo.remove_final_measurements(inplace=False)).equiv(
                    Operator(QuantumCircuit(5))
                )
            )

    def test_rejection(self):
        for counts in ({"000": 5}, {"00": 3}, {"0a": 5}):
            with self.assertRaises(ValueError):
                summarize_counts(counts, 5, 2)
        self.assertFalse(check_axiom_reports("", ["ok"]))
        self.assertFalse(check_axiom_reports("'ok' depends on axioms: [sorryAx]", ["ok"]))
        self.assertFalse(check_axiom_reports("'other' depends on axioms: [propext]", ["ok"]))

    def test_mismatched_bridge_rejected(self):
        edges = [(0, 1), (1, 2)]
        pair = PGate("CX", 0, 2)
        payload = [pair, PGate("RZ", 2, angle=0.6, angle_sym="θ 0"), pair]
        chunks = resynthesize_parametric(payload, 3, dict.fromkeys(edges, 0.01))
        chunks[0].resynth.pop()
        ok, _, err = emit_and_verify_lean_cert(LEAN_ROOT, "BadBridge", 3, edges, chunks)
        self.assertFalse(ok)
        self.assertIn("error:", err)

    def test_saved_results(self):
        for width in (36, 50):
            path = Path(__file__).resolve().parents[1] / "results" / f"ibm_fez_live_{width}q.json"
            data = json.loads(path.read_text())
            self.assertEqual(data["active_qubits"], width)
            self.assertEqual(len(data["hardware_results"]), 3)
            edges = {tuple(e[:2]) for e in data["live_edge_errors"]}
            self.assertTrue(edges.isdisjoint(tuple(e["edge"]) for e in data["quarantined_couplers"]))
            payload = [PGate(**g) for g in data["payload"]]
            errors = {(a, b): err for a, b, err in data["live_edge_errors"]}
            chunks = resynthesize_parametric(payload, data["backend_num_qubits"], errors)
            self.assertEqual(payload, [g for ch in chunks for g in ch.orig])
            self.assertEqual(
                [PGate(**g) for g in data["rewritten"]], [g for ch in chunks for g in ch.resynth]
            )
            ok, _, err = emit_and_verify_lean_cert(
                LEAN_ROOT, f"Replay{width}", data["backend_num_qubits"], sorted(edges), chunks
            )
            self.assertTrue(ok, err)
            for key, stats in data["hardware_results"].items():
                n = data["shots"]
                self.assertEqual(stats, summarize_counts(data["counts"][key], n, width))
                ci = binomtest(stats["zero_count"], n).proportion_ci(method="wilson")
                for actual, expected in zip(stats["p_zero_ci95"], ci):
                    self.assertAlmostEqual(actual, expected)
                qc = qasm2.loads(
                    data["mirror_qasm2"][key], custom_instructions=qasm2.LEGACY_CUSTOM_INSTRUCTIONS
                )
                self.assertEqual(qc.depth(), data["mirror"][key]["depth"])
                self.assertEqual(qc.count_ops()["cz"], 2 * data["forward"][key]["two_q"])
                self.assertEqual(qc.count_ops()["cz"], data["mirror"][key]["two_q"])
                # Compare the two physical halves up to disjoint gate ordering
                # and single-qubit global phases, without a 156-qubit statevector.
                split, end = [i for i, inst in enumerate(qc.data) if inst.operation.name == "barrier"]
                left = wire_segments(qc, qc.data[:split])
                right = wire_segments(
                    qc,
                    [
                        inst.replace(operation=inst.operation.inverse())
                        for inst in reversed(qc.data[split + 1 : end])
                    ],
                )
                for fwd, rev in zip(left, right):
                    self.assertEqual(len(fwd), len(rev))
                    for (a, m), (b, nmat) in zip(fwd, rev):
                        self.assertEqual(a, b)
                        self.assertTrue(m.equiv(nmat, atol=1e-10, rtol=1e-10))
                measured = {}
                for inst in qc.data:
                    wires = [qc.find_bit(q).index for q in inst.qubits]
                    if inst.operation.name == "measure":
                        measured[qc.find_bit(inst.clbits[0]).index] = wires[0]
                    if inst.operation.name == "cz":
                        self.assertIn(tuple(sorted(wires)), edges)
                layout = data["layouts"][key]
                inputs = list(range(width)) if key == "qiskit_o3_free" else data["active_nodes"]
                expected = [layout["initial_index_layout"][i] for i in inputs]
                self.assertEqual(layout["measured_physical_by_clbit"], expected)
                self.assertEqual(measured, dict(enumerate(expected)))


if __name__ == "__main__":
    unittest.main()
