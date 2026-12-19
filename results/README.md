# Benchmark Records

This directory holds the JSON datasets, Markdown tables, and live IBM Quantum hardware records referenced in [`paper/main.pdf`](../paper/main.pdf).

- **Offline checks.** Run `python sim/test_ibm_live_bench.py` from the repository root to replay both symbolic bridge proofs and check the saved mirror circuits, measurement maps, and shot statistics. No IBM account is required. The tests check internal consistency and cannot authenticate the source of the histograms.
- **Figures.** Run `python paper/make_figures.py` from the repository root to regenerate Figures 1–3 from the routing, surface-code, and bicycle-code JSON files.

## Live IBM Heron r2 mirror jobs (`ibm_fez`)

On December 19, 2026, [the benchmark](../sim/ibm_live_bench.py) ran one three-circuit `SamplerV2` job per width on IBM's 156-qubit `ibm_fez` processor using Qiskit 2.6.3 and `qiskit-ibm-runtime` 0.53.0. Each arm received **4,096 shots**. Within the selected register, the script excluded edges in descending order of calibrated CZ error, skipping any removal that would disconnect the register. All three arms avoided those edges. Each forward circuit was followed by its own physical inverse.

| Record | IBM Job ID | Excluded physical CZ edges | All-zero hits (bridge / pinned / free) |
| --- | --- | --- | ---: |
| [36 wires](ibm_fez_live_36q.json) | `dcj8rh4f4m3s73cehio0` | (26, 27), (21, 36) | 0 / 24 / 65 |
| [50 wires](ibm_fez_live_50q.json) | `dcj8sjks3rfc73bamuv0` | (27, 28), (26, 27), (11, 18) | 0 / 1 / 39 |

### Replaying the circuits

When we rebuilt the six circuits offline from the saved calibration data, all layouts, CZ counts, and depths matched. Each pinned Qiskit mirror differed from its saved OpenQASM export by less than $10^{-15}$ radians in one $R_Z$ angle. Both halves passed the numerical equivalence check up to global phase.

### Schema notes

- `active_nodes` gives the starting physical register for both pinned arms. The `payload` touches 30 inputs at 36 wires and 36 at 50 wires. Lean checks the bridge result (`rewritten`) for symbolic equivalence to the payload and adjacency in the supplied packed table.
- `layouts` stores each arm's initial and final physical maps, including ancillas. Indexing the initial map by `input_indices` gives `measured_physical_by_clbit`. Classical bit 0 appears at the right of Qiskit count strings. The field `unmeasured_touched` lists extra routing workspace.
- `mirror_qasm2` contains OpenQASM 2 exports of the physical mirror circuits. The `forward` and `mirror` records give gate counts, unscheduled depth, and a gate-error product (`fidelity`) that omits idle and readout errors. The separate `mirror_sanity_8q_p0` check uses an eight-qubit state vector.
- `counts` holds raw bitstring histograms. The `hardware_results` summaries give all-zero fractions and marginal 95% Wilson intervals under a binomial shot model. The field `per_qubit_bit_error` is the fraction of ones across all measured bits and shots. It includes errors throughout the circuit. One job per width cannot measure drift across runs.

## Offline simulation & verification benchmarks

An eight-core Apple M1 running Linux hosted the routing, peephole, surface-code, and latency runs. The bivariate bicycle study ran on a cloud VM. Timings and unseeded solver outputs can vary.

| Record | Script in `sim/` | Description |
| --- | --- | --- |
| [Routing](routing_bench.json) and [summary](routing_bench_results.md) | `routing_bench.py` | Five compiler configurations across 72 synthetic instances and 16 sampled `v2` Lean certificates (Figure 1). |
| [Structured peephole](pyzx_lean_results.json) | `pyzx_lean_verify.py` | 13 certified Clifford+$T$ optimizations. Totals use each PyZX pipeline's completed subset. The 120 s per-circuit limit applies to `full_optimize` and `full_reduce` with extraction. |
| [Random peephole](zx_neutral_check.json) | `zx_neutral_check.py` | Ten random circuits. PyZX checked our output against the input at 20 wires. At 50 wires we compared counts only. |
| [Surface code](qec_dead_qubit.json) | `qec_dead_qubit_bench.py` | Single dead-data-qubit ablation separating merged-check order ($d=6$) from bulk plaquette order (Figure 2). |
| [Multi-dropout QEC](qec_multidrop_gross.json) | `qec_multidrop_gross_bench.py` | Additional multi-dropout surface-code cases and Gross decoding with min-sum BP alone. |
| [Bicycle codes](self_healing_qldpc.json) | `self_healing_qldpc_bench.py` | Gross and Two-Gross CP-SAT schedules with Stim and BP+OSD block failure counts. Figure 3 uses `bposd_benchmarks`. Manually added `lean4_verification` metadata does not certify these schedules. |
| [Negative tests](ai_bug_catch.json) | `ai_bug_catch_bench.py` | 60 malformed certificate templates across six defect classes and 20 valid controls (no LLM generation). |
| [Scaling](scaling_wall.json), [daemon](warm_daemon.json), [windows](windowed_scale.json) | `scaling_wall_bench.py`, `lean_daemon.py`, `windowed_scale_bench.py` | Register-width scaling (10–1,024 wires), cold CLI vs. warm LSP latency, and 8-core parallel windowed checking. |

## Archive (`results/archive/`)

These records preserve earlier protocols and exploratory runs. The paper's main tables exclude them.

- `ibm_fez_summary_36q.json` and `ibm_fez_summary_50q.json` summarize jobs `dcj8i3hkg2os73ekmc40` and `dcj8i8u3bgfs73doo5mg`. Selecting touched wires could include routing workspace and omit idle inputs in the free-layout arm. The summaries lack the physical maps needed to reconstruct that selection.
- `routing_fixed_rz.json` used a target advertising only a zero-angle $R_Z$. The main records use a parameterized $R_Z(\theta)$.
- Exploratory cloud records covering transversal logical CNOTs, flag qubits, multi-outage `v1` sweeps, cross-ISA synthesis, dynamical decoupling, and photonic meshes.
