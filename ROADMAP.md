# Engineering Roadmap

**Initial qubit placement is the next question to test.** In the [72-instance comparison](paper/main.pdf), our permutation-tracking router (`v2`) used 7.4% fewer native two-qubit gates on average than Qiskit `O3` from the same starting layout. Giving Qiskit the freedom to choose that layout cut its own mean count from 230.7 to 94.5. How much of that gain can a router retain while proving where each logical qubit starts and ends?

Today, each routing certificate starts with a placed circuit and ends with a symbolic gate list. Two steps still need independent checks before a proof can cover the native circuit a compiler emits. The first assigns logical inputs to physical wires. The second translates the routed gates into the device's native operations.

## Completed

- **Lean 4.20.0 library.** The 20 modules contain 11,743 lines and 998 non-internal theorems covering exact $\mathbb{Z}[\omega, \tfrac{1}{2}]$ semantics, symbolic $R_Z$ rotations, output permutations, and routing gate counts. The library uses no Mathlib, `sorry`, `native_decide`, or custom axioms.
- **Coupling map.** `EagleTableSound.lean` proves that the packed Eagle table matches the explicit 143-edge list. A Python check compares that list with `FakeSherbrooke` minus edge `(19, 20)`.
- **Compiler benchmarks.** We compared five routing configurations and checked all 16 sampled `v2` certificates in Lean. We also compared 13 certified Clifford+$T$ peephole optimizations with PyZX.
- **IBM Heron r2 experiments.** Two `ibm_fez` mirror jobs compared the bridge router (`v1`) with pinned and free-layout Qiskit `O3` at 36 and 50 wires. [The offline tests](sim/test_ibm_live_bench.py) replay the symbolic bridge proofs and check the saved circuits, layouts, and shot statistics.
- **Quantum error correction.** Lean bounds fault propagation in individual checks. A separate Stim experiment at $d=6$ varies the order of gates in the merged checks while holding the bulk plaquette order fixed.
- **Lean language server.** The client in `sim/lean_daemon.py` now distinguishes responses from server requests with matching JSON-RPC IDs and enforces timeouts. It rejected 60 malformed certificate templates across six defect classes.

## Next priorities

1. **Certify initial placement.** Use `mapPCircuit` and `PCircuitEquivPerm` to track logical inputs from their first physical assignment through the final output permutation. Compare the resulting pipeline with free-layout Qiskit on identical inputs.
2. **Extend certificates through native lowering.** Check each packed coupling table against an independent device specification. Verify gate direction, native decomposition, and the connection between the symbolic rotations and emitted angles.
3. **Construct a real-angle `PhaseModel`.** Instantiate continuous rotations under the half-angle convention and connect symbolic proofs to numerical approximation error bounds.
4. **Broaden benchmark coverage.** Certify all 72 routing instances, evaluate standard arithmetic suites (Nam et al.) and QASMBench, and report certificate size and latency by circuit family.
5. **Repeat the hardware comparison.** Test `v2` on `ibm_fez` across transpiler seeds. Randomize job order, record scheduled durations, match readout sets where possible, and pair mirrors with independent checks of the forward circuit.
6. **Code-level QEC formalization.** Derive bivariate bicycle parity-check matrices and logical bases directly in Lean, and benchmark CP-SAT schedules against Bravyi et al.'s published seven-layer circuit over $d$ rounds in both memory bases with idle noise and realistic connectivity.
