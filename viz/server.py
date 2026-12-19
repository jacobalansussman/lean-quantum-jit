#!/usr/bin/env python3
"""
viz/server.py — Interactive 127-Qubit IBM Eagle Heavy-Hex Show-and-Tell Server.

Run:
    python3 viz/server.py --port 8765

Then open http://localhost:8765 in any browser to click couplers on a 127-qubit
heavy-hex topology, mark them dead, see the bridge detour and a gate-error-product
fidelity estimate, and inspect the emitted Lean 4 certificate text.

Illustration only: coupler error rates are sampled synthetically (seed 42), and the
server emits certificate text without running Lean on it.

Standard library only (imports `sim/drift_resynth.py`).
"""

from __future__ import annotations

import argparse
import json
import sys
import tempfile
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Dict, List, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "sim"))

import drift_resynth as dr  # noqa: E402


def compute_eagle_127_coords() -> Dict[int, Tuple[float, float]]:
    """Exact 2D heavy-hex coordinates (col, row) for all 127 IBM Eagle qubits."""
    coords: Dict[int, Tuple[float, float]] = {}

    # Horizontal rows (y = 0, 2, 4, 6, 8, 10, 12)
    row_specs = [
        (0, 13, 0, 0),    # Row 0: q0..q13 at x = 0..13, y = 0
        (18, 32, 0, 2),   # Row 1: q18..q32 at x = 0..14, y = 2
        (37, 51, 0, 4),   # Row 2: q37..q51 at x = 0..14, y = 4
        (56, 70, 0, 6),   # Row 3: q56..q70 at x = 0..14, y = 6
        (75, 89, 0, 8),   # Row 4: q75..q89 at x = 0..14, y = 8
        (94, 108, 0, 10), # Row 5: q94..q108 at x = 0..14, y = 10
        (113, 126, 1, 12),# Row 6: q113..q126 at x = 1..14, y = 12
    ]
    for start, end, x0, y in row_specs:
        for idx, q in enumerate(range(start, end + 1)):
            coords[q] = (float(x0 + idx), float(y))

    # Vertical bridge qubits positioned midway between top_q and bot_q
    bridges = [
        (14, 0, 18), (15, 4, 22), (16, 8, 26), (17, 12, 30),
        (33, 20, 39), (34, 24, 43), (35, 28, 47), (36, 32, 51),
        (52, 37, 56), (53, 41, 60), (54, 45, 64), (55, 49, 68),
        (71, 58, 77), (72, 62, 81), (73, 66, 85), (74, 70, 89),
        (90, 75, 94), (91, 79, 98), (92, 83, 102), (93, 87, 106),
        (109, 96, 114), (110, 100, 118), (111, 104, 122), (112, 108, 126),
    ]
    for bq, top_q, bot_q in bridges:
        x1, y1 = coords[top_q]
        x2, y2 = coords[bot_q]
        coords[bq] = ((x1 + x2) / 2.0, (y1 + y2) / 2.0)

    assert len(coords) == 127, f"Expected 127 qubit coords, got {len(coords)}"
    return coords


N_QUBITS, ALL_EDGES = dr.build_ibm_eagle_127()
ALL_EDGE_SET = set(ALL_EDGES)
BASELINE_ERRORS = dr.sample_calibration_errors(ALL_EDGES, seed=42)
QUBIT_COORDS = compute_eagle_127_coords()
INDEX_HTML = (Path(__file__).resolve().parent / "index.html")


def run_resynth_payload(dead_list: List[List[int]]) -> Dict[str, object]:
    t0 = time.perf_counter()
    dead_couplers: Set[dr.Edge] = set()
    for pair in dead_list:
        if len(pair) == 2:
            e = dr.canon_edge(int(pair[0]), int(pair[1]))
            if e in ALL_EDGE_SET:
                dead_couplers.add(e)

    live_edges = [e for e in ALL_EDGES if e not in dead_couplers]
    live_errors = {e: BASELINE_ERRORS[e] for e in live_edges}

    # Build demo circuit; if no dead couplers selected, still run baseline circuit with (19, 20) as target
    demo_seed_dead = dead_couplers if dead_couplers else {(19, 20)}
    orig_circuit = dr.build_demo_127q_circuit(demo_seed_dead)

    try:
        chunks = dr.resynthesize_circuit(orig_circuit, N_QUBITS, live_errors)
    except RuntimeError as exc:
        return {"ok": False, "error": str(exc)}

    naive_circuit = [g for ch in chunks for g in ch.naive]
    resynth_circuit = [g for ch in chunks for g in ch.resynth]

    orig_m = dr.circuit_metrics(orig_circuit, live_errors)
    naive_m = dr.circuit_metrics(naive_circuit, live_errors)
    resynth_m = dr.circuit_metrics(resynth_circuit, live_errors)

    # Identify active detour edges and fused CZ edges for visualization
    detour_edges: Set[dr.Edge] = set()
    cz_edges: Set[dr.Edge] = set()
    passes = []
    for idx, ch in enumerate(chunks):
        if ch.kind == "KEEP":
            continue
        if ch.kind in ("LINEAR_BRIDGE", "LINEAR_BRIDGE_CANCEL"):
            for g in ch.resynth:
                if g.is_two_qubit() and g.q2 is not None:
                    detour_edges.add(dr.canon_edge(g.q1, g.q2))
        elif ch.kind == "H_CX_H_TO_CZ":
            c_q = int(ch.meta["c"])
            t_q = int(ch.meta["t"])
            cz_edges.add(dr.canon_edge(c_q, t_q))
        passes.append({
            "chunk": idx,
            "kind": ch.kind,
            "meta": ch.meta,
            "naive_2q": sum(1 for g in ch.naive if g.is_two_qubit()),
            "resynth_2q": sum(1 for g in ch.resynth if g.is_two_qubit()),
        })

    # Emit Lean 4 certificate text in-memory via temp file
    with tempfile.NamedTemporaryFile(suffix=".lean", delete=True) as tf:
        p = Path(tf.name)
        dr.emit_lean_certificate(p, N_QUBITS, live_edges, dead_couplers or {(19, 20)}, chunks)
        lean_cert = p.read_text(encoding="utf-8")

    synth_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "ok": True,
        "synth_ms": round(synth_ms, 2),
        "n_qubits": N_QUBITS,
        "live_couplers": len(live_edges),
        "total_couplers": len(ALL_EDGES),
        "dead_couplers": [list(e) for e in sorted(dead_couplers)],
        "detour_edges": [list(e) for e in sorted(detour_edges)],
        "cz_edges": [list(e) for e in sorted(cz_edges)],
        "metrics": {
            "orig": orig_m,
            "naive": naive_m,
            "resynth": resynth_m,
        },
        "passes": passes,
        "lean_certificate": lean_cert,
    }


class VizHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt: str, *args) -> None:
        pass

    def _send_json(self, code: int, obj: object) -> None:
        raw = json.dumps(obj).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.end_headers()
        self.wfile.write(raw)

    def do_GET(self) -> None:
        if self.path in ("/", "/index.html"):
            html = INDEX_HTML.read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(html)))
            self.end_headers()
            self.wfile.write(html)
            return
        if self.path == "/api/topology":
            self._send_json(200, {
                "n_qubits": N_QUBITS,
                "qubits": [
                    {"id": q, "x": QUBIT_COORDS[q][0], "y": QUBIT_COORDS[q][1]}
                    for q in range(N_QUBITS)
                ],
                "edges": [
                    {"u": u, "v": v, "err": BASELINE_ERRORS[(u, v)]}
                    for (u, v) in ALL_EDGES
                ],
            })
            return
        self._send_json(404, {"error": "not found"})

    def do_POST(self) -> None:
        if self.path == "/api/resynth":
            length = int(self.headers.get("Content-Length", "0"))
            raw = self.rfile.read(length) if length > 0 else b"{}"
            try:
                body = json.loads(raw.decode("utf-8"))
            except Exception:
                self._send_json(400, {"error": "invalid json"})
                return
            dead = body.get("dead_couplers", [[19, 20]])
            self._send_json(200, run_resynth_payload(dead))
            return
        self._send_json(404, {"error": "not found"})


def main() -> None:
    ap = argparse.ArgumentParser(description="Interactive 127-qubit IBM Eagle Lean-Quantum-JIT Visualizer")
    ap.add_argument("--host", default="127.0.0.1")
    ap.add_argument("--port", type=int, default=8765)
    args = ap.parse_args()
    srv = ThreadingHTTPServer((args.host, args.port), VizHandler)
    print(f"lean-quantum-jit visualizer listening on http://{args.host}:{args.port}")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()


if __name__ == "__main__":
    main()
