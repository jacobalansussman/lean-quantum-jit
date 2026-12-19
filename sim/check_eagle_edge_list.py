#!/usr/bin/env python3
"""Check that the Lean edge list `GeneratedCert.liveCouplers` is the IBM Eagle coupling map.

`lean/QuantumJIT/EagleTableSound.lean` proves in the Lean kernel that the packed coupling
table used by the 127-qubit demos agrees with the explicit edge list
`QuantumJIT.GeneratedCert.liveCouplers`.  That list is itself only *claimed* to be the
127-qubit heavy-hex coupling map with coupler (19, 20) removed.  This script closes the
remaining (non-Lean) link: it parses the list out of the Lean source and compares it with the
`FakeSherbrooke` calibration snapshot shipped in `qiskit-ibm-runtime`.

Exit status 0 iff the Lean list equals the device's undirected edge set minus the dead
couplers.  Usage:

    python sim/check_eagle_edge_list.py [--dead 19,20]
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
LEAN_FILE = REPO / "lean" / "QuantumJIT" / "GeneratedCert.lean"


def lean_edges(path: Path) -> list[tuple[int, int]]:
    src = path.read_text()
    m = re.search(r"def liveCouplers[^\n]*:=\s*\[(.*?)\]", src, flags=re.S)
    if m is None:
        raise SystemExit(f"could not find `def liveCouplers` in {path}")
    return [(int(a), int(b)) for a, b in re.findall(r"\(q (\d+), q (\d+)\)", m.group(1))]


def device_edges() -> tuple[int, set[frozenset[int]]]:
    from qiskit_ibm_runtime.fake_provider import FakeSherbrooke

    backend = FakeSherbrooke()
    edges = {frozenset(e) for e in backend.coupling_map.get_edges()}
    return backend.num_qubits, edges


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--dead", default="19,20",
                    help="dead couplers removed from the device map, e.g. '19,20;40,41'")
    ap.add_argument("--lean-file", type=Path, default=LEAN_FILE)
    args = ap.parse_args()

    dead = {frozenset(int(x) for x in pair.split(",")) for pair in args.dead.split(";") if pair}
    listed = lean_edges(args.lean_file)
    listed_set = {frozenset(e) for e in listed}
    n, dev = device_edges()
    expected = dev - dead

    print(f"device          : FakeSherbrooke, {n} qubits, {len(dev)} undirected couplers")
    print(f"dead couplers   : {sorted(tuple(sorted(d)) for d in dead)}")
    print(f"Lean list       : {len(listed)} entries, {len(listed_set)} distinct undirected")

    ok = True
    if len(listed) != len(listed_set):
        print("FAIL: the Lean list contains duplicate couplers")
        ok = False
    if not dead <= dev:
        print(f"FAIL: dead couplers not on the device: {sorted(tuple(sorted(d)) for d in dead - dev)}")
        ok = False
    extra = listed_set - expected
    missing = expected - listed_set
    if extra:
        print(f"FAIL: in Lean but not live on the device: {sorted(tuple(sorted(e)) for e in extra)}")
        ok = False
    if missing:
        print(f"FAIL: live on the device but missing in Lean: {sorted(tuple(sorted(e)) for e in missing)}")
        ok = False
    print("PASS: Lean edge list == device coupling map minus dead couplers" if ok else "MISMATCH")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
