# lean-quantum-jit

**A quantum compiler can preserve exactly what a circuit computes and still make it more vulnerable to faults.**

In a [surface-code simulation](results/qec_dead_qubit.json), we changed only the order of the CNOT gates in two stabilizer measurements around a disabled data qubit. Both schedules measured the same stabilizers. At $d=6$ and $p=0.001$, the observed logical failure rate more than doubled, from **44 to 93 failures in 800,000 shots per schedule**.

Why does gate order matter for quantum error correction? A fault on the ancilla that measures a stabilizer can spread to the data qubits it interacts with next. Reorder those gates and you change which qubits the fault can reach.

`lean-quantum-jit` uses **Lean 4** to prove that a routed circuit preserves the intended computation and to bound the residual error from a single ancilla fault in an individual check. We use circuit simulations to estimate logical failure rates. In separate experiments on IBM Heron hardware, we measure how often a compiled circuit followed by its own inverse returns all zeros.

[Read the paper](paper/main.pdf) · [Inspect the proof](lean/QuantumJIT/DemoPermuted127.lean) · [Explore the benchmarks](results/README.md) · [Roadmap](ROADMAP.md)

## How do you check a route?

Your circuit calls for a CNOT on qubits 19 and 20. The compiler puts it on wires 2 and 3. **Did it get that right?**

In [our 127-qubit Eagle example](lean/QuantumJIT/DemoPermuted127.lean), yes. We disable the connection between wires 19 and 20. To bring the two qubits together for a rotation, the router moves each one five hops. They meet on wires 2 and 3. The next gate needs the same pair, so leaving them there saves ten SWAPs.

Now change the target from wire 3 to wire 1. Wire 2 connects to both, so either gate passes a connectivity check. Even a perfect round trip misses the mistake. Run either circuit followed by its own inverse on an ideal device and you get your input back.

The Python router builds a proof for each route you want to verify. You can check it on a laptop before running the circuit on a quantum processor. This approach, called **translation validation**, lets you try new routing strategies and reuse the same proof library. Lean checks two properties of each proposed rewrite.

1. **Equivalence.** For every input state in the model, the output amplitudes agree with those of the original circuit after accounting for the declared qubit permutation.
2. **Connectivity.** Every two-qubit gate uses an allowed edge of the supplied coupling map.

By combining local gate identities, Lean can check the whole route without building a state vector of $2^{127}$ amplitudes. The [proof covers the symbolic circuit](#verification-scope) before the compiler translates it into native gates.

## Highlights at a glance

- **Lean 4.20.0 library.** [20 modules](lean/QuantumJIT/) with 11,743 lines and **998 non-internal theorems**. No Mathlib, `sorry`, `native_decide`, or custom axioms. [Inspect the axiom audit](lean/AxiomSweep.lean). A separate [Lean 4.37.1 project](https://github.com/jacobalansussman/lean-quantum-jit-palomar) lets you check 12 routing and fault-propagation claims with Lean, NanoDa and con-ron.
- **Verification time.** Lean checked all 16 sampled routing certificates on 127- and 133-qubit registers, with a median check time of **7.9 s**. On ten small test cases, a warm Lean server reduced median latency from 127 ms to **55 ms**.
- **Routing on two device snapshots.** Across 72 instances with fixed starting positions, our permutation-tracking router (`v2`) used **7.4% fewer native two-qubit gates** on average than pinned Qiskit `O3` at **15.4% greater depth**. Letting Qiskit choose the starting positions cut its own mean count from 230.7 to 94.5.
- **Two jobs on IBM Heron r2.** In a 36-wire mirror circuit, the bridge router (`v1`) used **20 fewer CZ gates** than pinned Qiskit. Its circuit was also **2.36× as deep** and never returned all zeros in 4,096 shots, while pinned Qiskit did so 24 times. One job per width cannot isolate the effect of depth.

---

## Dead-coupler routing benchmarks

We compared five configurations on 72 synthetic instances using the `FakeSherbrooke` (127-qubit) and `FakeTorino` (133-qubit) snapshots. Each circuit had 25–55 input wires. We varied the circuit family, random seed, and number of disabled edges (one, three, or five). Pinning fixes the initial qubit assignment. Each compiler still applies its own optimizations.

| Compiler | Initial placement | Mean two-qubit gates | Mean depth |
| --- | --- | ---: | ---: |
| **Qiskit `O3`** | Free | **94.5** | **92.8** |
| Qiskit `O3` | Pinned | 230.7 | 183.2 |
| pytket routing pipeline | Pinned | 236.1 | 232.9 |
| Layout-preserving bridges (`v1`) | Pinned | 366.4 | 698.7 |
| **Permutation tracking (`v2`)** | Pinned | **213.6** | 211.5 |

- **Fixed placement.** `v2` used fewer two-qubit gates than pinned Qiskit in 44 of 72 cases and tied in six. Mean counts fell for Trotter (−16.3%) and GHZ (−11.2%) and rose slightly for QAOA (+0.6%) and phase gadgets (+2.1%). In some GHZ cases the generator appends a CNOT that cancels against the router's own bridge, which favors `v2`. See the [per-family breakdown](results/routing_bench_results.md).
- **Certification.** The 16 verified `v2` cases cover all four families and both devices at seed 0 with one or five disabled edges. They include up to 682 routed gates. With four checks running in parallel, the slowest took 52.6 s.

---

## Live experiments on IBM Heron r2 (`ibm_fez`)

We ran one three-circuit `SamplerV2` job at each width on [IBM's 156-qubit Heron r2 processor](https://quantum.cloud.ibm.com/docs/en/ibm-quantum-compute/qpu-information), with 4,096 shots per circuit. Within each selected register we excluded high-error edges in descending order of calibrated CZ error, skipping any removal that would disconnect the register. All three arms respected the same exclusions. Lean checked the **symbolic forward rewrite for the bridge arm**. Each hardware circuit ran the native forward circuit, a barrier, and then its own physical inverse.

| Measured wires | Compiler | Mirror CZ gates | Depth | All-zero shots | Return (%) [95% Wilson CI] |
| ---: | --- | ---: | ---: | ---: | ---: |
| [36](results/ibm_fez_live_36q.json) | Bridge (`v1`) | 316 | 809 | 0 | 0 [0, 0.094] |
| 36 | Qiskit `O3` (pinned) | 336 | 343 | 24 | 0.586 [0.394, 0.870] |
| 36 | Qiskit `O3` (free) | **226** | 449 | **65** | **1.587 [1.247, 2.017]** |
| [50](results/ibm_fez_live_50q.json) | Bridge (`v1`) | 528 | 1,277 | 0 | 0 [0, 0.094] |
| 50 | Qiskit `O3` (pinned) | 442 | 526 | 1 | 0.024 [0.004, 0.138] |
| 50 | Qiskit `O3` (free) | **250** | **324** | **39** | **0.952 [0.697, 1.299]** |

**Free-layout Qiskit recorded the most all-zero outcomes at both widths.** At 36 wires its mirror was deeper than pinned Qiskit's (449 vs. 343), yet it returned all zeros 65 times vs. 24. At 50 wires the two pinned arms recorded just one hit between them, too few to distinguish their return rates.

The payloads touched 30 of the 36 input wires and 36 of the 50. We measured every logical input at its initial physical location, including idle inputs and excluding extra routing workspace. Free-layout Qiskit shared just 3 of 36 and 8 of 50 measured wires with the pinned arms. Depth counts virtual $R_Z$ gates and gives no direct measure of elapsed time. With one job per width, we cannot separate the effects of depth, qubit choice, and device noise. The intervals describe shot uncertainty within each arm.

---

## Verification scope

- **Exact Clifford+$T$ semantics.** Amplitudes lie in $\mathbb{Z}[\omega, \tfrac{1}{2}]$ with $\omega = e^{i\pi/4}$. `CircuitEquiv` requires pointwise equality for every input state, including global phase. The library does not separately prove gate unitarity.
- **Parametric rotations.** `PhaseModel` states the algebraic laws used to reason about $R_Z(\theta)$. The library constructs one model (`PhaseModel.cliffordT`, eight phases). Continuous rotations and floating-point conversion remain outside the proofs.
- **Routing and gate counts.** `PCircuitEquivPerm` carries a bijective output permutation with both inverse proofs. For $k \ge 2$ hops, `GateCounts.lean` proves exact CNOT counts of $4k-4$ for a linear bridge and $3k-2$ for one-way and meet-in-the-middle SWAP chains. Python measures depth.
- **Coupling maps and trust.** `EagleTableSound.lean` proves that the Eagle demo's packed lookup table matches its explicit 143-edge list. `sim/check_eagle_edge_list.py` compares that list with `FakeSherbrooke` minus edge `(19, 20)`. Benchmark certificates rely on Python to encode the intended circuits and coupling table. They stop before native lowering, inversion, and measurement.
- **Axiom footprint.** Of the 998 non-internal theorems, 567 are axiom-free, 407 use only `propext` and/or `Quot.sound`, and 24 also use `Classical.choice`. None depend on `sorryAx`, `Lean.ofReduceBool`, or custom axioms.

---

## Additional experiments in the repo

- **Clifford+$T$ peephole optimization.** On 13 structured circuits, the certified pass and PyZX `full_reduce` with extraction each produced 261 $T$ gates in total. The median certificate check took 2.0 s. On ten random circuits, our pass removed 12.7% of $T$ gates and PyZX `basic_optimization` removed 30.7%. We generated no Lean certificates for the random sweep.
- **Quantum error correction.** In [the Lean example](lean/QuantumJIT/QEC.lean) at $d=5$, the worst-case residual error from a single ancilla fault has weight 1 or 2 depending on gate order, after accounting for local gauge operators. The [simulation above](sim/qec_dead_qubit_bench.py) uses a separate $d=6$ patch, six rounds of $Z$ memory, and $p=0.001$. The paper also compares Gross and Two-Gross schedules under BP+OSD decoding.
- **Lean language server.** The ten latency cases included two invalid certificates. In a separate test, the client rejected all 60 malformed templates across six defect classes and accepted all 20 valid controls.
- **Interactive visualizer.** Run `python viz/server.py --port 8765` and open [the local demo](http://127.0.0.1:8765/) to disable couplers on a 127-qubit lattice and inspect the detour. The [visualizer](viz/) uses synthetic error rates and displays certificate text without invoking Lean.

---

## Quick start & offline verification

With `elan` and Python 3.12 installed, run the following commands from the repository root. After setup, the tests replay both bridge proofs and check the saved circuits, layouts, counts, and intervals offline. No IBM account is needed.

```bash
(cd lean && lake build && lake env lean AxiomSweep.lean)
python -m pip install -r requirements.txt
python sim/check_eagle_edge_list.py
python sim/test_ibm_live_bench.py
python sim/ibm_live_bench.py --dry-run --qubits 36
```

`--dry-run` builds a local workload from a device snapshot. Only `--live` submits to IBM Quantum. See [the benchmark records](results/README.md) for job IDs, JSON fields, and scripts.

### Reproducing benchmarks & building the paper

Set `QJIT_RESULTS_DIR` to a scratch directory to keep fresh benchmark outputs separate from the checked-in results. The figure script always reads from `results/`. If your shell defaults to another Lean version, set `QJIT_LEAN_BIN` to the Lean 4.20.0 executable.

```bash
python sim/routing_bench.py
python sim/pyzx_lean_verify.py
python sim/zx_neutral_check.py
python sim/qec_dead_qubit_bench.py
python sim/qec_multidrop_gross_bench.py
python sim/ai_bug_catch_bench.py
python sim/scaling_wall_bench.py
python sim/lean_daemon.py
python sim/windowed_scale_bench.py
python sim/self_healing_qldpc_bench.py

# Regenerate figures from results/ and rebuild paper/main.pdf
python paper/make_figures.py
(cd paper && tectonic main.tex)
```

## License & citation

Released under the [MIT License](LICENSE).

Jacob Sussman. [*Verifying Quantum Circuit Rewrites in Lean 4*](paper/main.pdf). 2026.
