# Routing around disabled couplers

A routing benchmark depends on which choices the compiler gets to make. We compare routes from a common starting layout, then let Qiskit choose the layout as well.

We tested **72 synthetic cases** on two calibration snapshots, `FakeSherbrooke` (127-qubit Eagle r3 with ECR) and `FakeTorino` (133-qubit Heron r1 with CZ). For each device we varied the circuit family, random seed and number of disabled couplers (one, three or five). Circuits used 36.6 qubits on average.

The pinned configurations start on the same physical qubits. Their optimization and native gate decompositions differ. Free-layout Qiskit chooses a placement for the compact input on the same reduced graph.

## Summary over all instances

Each W/T/L column counts wins, ties and losses for `v2` against that row. Fewer two-qubit gates (2Q), lower depth and a higher score count as wins in their respective columns. Depth includes virtual rotations.

The score multiplies nominal gate success factors (1 − ε) for native entanglers, SX and X. We use the SX error for both single-qubit gates. The score omits idle and readout errors.

| Compiler | Lean certificate | Mean 2Q gates | Mean depth | Mean score | v2 W/T/L (2Q) | v2 W/T/L (score) | v2 W/T/L (depth) |
| :--- | :---: | ---: | ---: | ---: | :---: | :---: | :---: |
| **Qiskit `O3`, stock (free layout)** | no | **94.5** | **92.8** | **0.5568** | 15W / 0T / 57L | 15W / 0T / 57L | 17W / 0T / 55L |
| Qiskit `O3`, layout pinned | no | 230.7 | 183.2 | 0.2617 | 44W / 6T / 22L | 56W / 0T / 16L | 27W / 1T / 44L |
| pytket `FullPeepholeOptimise` + `RoutingPass`, placement pinned | no | 236.1 | 232.9 | 0.2576 | 50W / 4T / 18L | 56W / 0T / 16L | 56W / 0T / 16L |
| v1 (layout-preserving bridges) | no | 366.4 | 698.7 | 0.1311 | 72W / 0T / 0L | 72W / 0T / 0L | 72W / 0T / 0L |
| v2 (permutation-tracking, layout pinned) | `PCircuitEquivPerm` (sample) | 213.6 | 211.5 | 0.2806 | — | — | — |

- **Initial placement.** On circuits using 25–55 input wires, Qiskit averaged **230.7** native two-qubit gates with the layout pinned and **94.5** with free placement. Mean depth changed from 183.2 to 92.8.
- **Fixed placement.** For `v2`, the mean two-qubit count changed by -7.4% relative to pinned Qiskit O3 and -9.5% relative to pinned pytket. Mean depth changed by +15.4% relative to pinned Qiskit. The Trotter and GHZ families account for the savings.
- **Scores.** Dividing the `v2` score by each baseline score on each circuit gives geometric mean ratios of 1.19 (pinned Qiskit), 1.23 (pinned pytket) and 3.19 (bridges). Dividing the arithmetic means gives 1.07, 1.09 and 2.14, respectively.
- **Numerical check.** On an independent six-qubit example, the largest absolute difference between corresponding unitary entries after applying the output permutation was `5.12e-16`.
- **Formal checks.** Lean verified **16 of 16** sampled `v2` certificates (seed 0, one or five disabled couplers). Median check time was 7.9 s. The certificates cover equivalence up to permutation (`PCircuitEquivPerm`) and adjacency (`hardwareValidFast`) for the routed gate list. Translation to the native basis follows this check.

## Results by device and circuit family

Each cell gives the mean two-qubit count, depth and score across seeds and numbers of disabled couplers. The last three columns compare mean gate counts.

| Device | Family | Qiskit O3 stock (2Q / depth / score) | Qiskit O3 pinned | pytket pinned | v1 | v2 | v2 vs stock (2Q) | v2 vs pinned O3 (2Q) | v2 vs pinned pytket (2Q) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | ---: | ---: | ---: |
| `fake_sherbrooke` | `Clifford_T_PhaseGadget` | 32.0 / 25.9 / 0.7426 | 150.2 / 132.2 / 0.2853 | 154.7 / 122.3 / 0.2837 | 345.8 / 613.8 / 0.1207 | 154.6 / 158.4 / 0.2897 | +383.0% | +2.9% | -0.1% |
| `fake_sherbrooke` | `GHZ_Entangling_Ladder` | 115.9 / 146.9 / 0.3649 | 89.0 / 78.7 / 0.4504 | 93.0 / 92.1 / 0.4386 | 259.2 / 417.9 / 0.1548 | 79.0 / 65.7 / 0.4918 | -31.8% | -11.2% | -15.1% |
| `fake_sherbrooke` | `QAOA_MaxCut_2Layer` | 98.7 / 121.7 / 0.4522 | 299.0 / 296.0 / 0.0839 | 303.6 / 292.1 / 0.0872 | 422.7 / 721.6 / 0.0565 | 302.1 / 299.7 / 0.0946 | +206.2% | +1.0% | -0.5% |
| `fake_sherbrooke` | `Trotter_Ising_Chain` | 109.4 / 109.3 / 0.3889 | 374.0 / 370.1 / 0.0619 | 386.2 / 356.1 / 0.0630 | 428.9 / 656.0 / 0.0538 | 321.3 / 269.8 / 0.0804 | +193.6% | -14.1% | -16.8% |
| `fake_torino` | `Clifford_T_PhaseGadget` | 32.7 / 18.9 / 0.8248 | 139.3 / 65.6 / 0.3824 | 142.4 / 141.9 / 0.3763 | 313.8 / 607.9 / 0.2065 | 141.0 / 133.3 / 0.3878 | +331.6% | +1.2% | -1.0% |
| `fake_torino` | `GHZ_Entangling_Ladder` | 141.4 / 129.2 / 0.4822 | 97.6 / 78.6 / 0.5605 | 101.8 / 131.8 / 0.5433 | 280.6 / 660.2 / 0.2590 | 86.7 / 112.4 / 0.6012 | -38.7% | -11.2% | -14.8% |
| `fake_torino` | `QAOA_MaxCut_2Layer` | 95.6 / 74.0 / 0.6501 | 296.8 / 210.7 / 0.1757 | 301.3 / 342.1 / 0.1753 | 433.3 / 976.4 / 0.1242 | 297.2 / 333.8 / 0.1748 | +211.0% | +0.1% | -1.4% |
| `fake_torino` | `Trotter_Ising_Chain` | 130.2 / 116.9 / 0.5486 | 400.0 / 234.2 / 0.0934 | 405.4 / 385.0 / 0.0937 | 446.7 / 935.7 / 0.0736 | 326.9 / 319.2 / 0.1240 | +151.0% | -18.3% | -19.4% |

## Mean two-qubit count and score by number of disabled couplers

| `k_dead` | Qiskit O3 pinned | pytket pinned | v1 | v2 | v2 vs pinned O3 (2Q) | v2 vs pinned pytket (2Q) |
| :---: | :---: | :---: | :---: | :---: | ---: | ---: |
| 1 | 119.5 / 0.4046 | 119.6 / 0.4101 | 164.0 / 0.2842 | 111.6 / 0.4305 | -6.6% | -6.7% |
| 3 | 231.3 / 0.2326 | 238.6 / 0.2236 | 349.9 / 0.0861 | 206.1 / 0.2559 | -10.9% | -13.6% |
| 5 | 341.5 / 0.1479 | 350.0 / 0.1392 | 585.2 / 0.0231 | 323.1 / 0.1553 | -5.4% | -7.7% |

## Certificates for the sampled routes

| Cert Tag | Backend | Family | `k_dead` | Gates (Orig → Final) | Swaps | Lean 4 Status | Verify (ms) |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | ---: |
| `C00_sher_QAOA_1d_s0` | `fake_sherbrooke` | `QAOA_MaxCut_2Layer` | 1 | 218 → 291 | 23 | PASS (0 sorry, 0 native_decide) | 7499.4 |
| `C01_sher_QAOA_5d_s0` | `fake_sherbrooke` | `QAOA_MaxCut_2Layer` | 5 | 245 → 612 | 127 | PASS (0 sorry, 0 native_decide) | 52602.5 |
| `C02_sher_Clif_1d_s0` | `fake_sherbrooke` | `Clifford_T_PhaseGadget` | 1 | 101 → 102 | 14 | PASS (0 sorry, 0 native_decide) | 2209.4 |
| `C03_sher_Clif_5d_s0` | `fake_sherbrooke` | `Clifford_T_PhaseGadget` | 5 | 121 → 228 | 54 | PASS (0 sorry, 0 native_decide) | 7017.9 |
| `C04_sher_GHZ__1d_s0` | `fake_sherbrooke` | `GHZ_Entangling_Ladder` | 1 | 44 → 48 | 1 | PASS (0 sorry, 0 native_decide) | 1000.0 |
| `C05_sher_GHZ__5d_s0` | `fake_sherbrooke` | `GHZ_Entangling_Ladder` | 5 | 54 → 114 | 20 | PASS (0 sorry, 0 native_decide) | 3434.1 |
| `C06_sher_Trot_1d_s0` | `fake_sherbrooke` | `Trotter_Ising_Chain` | 1 | 294 → 371 | 23 | PASS (0 sorry, 0 native_decide) | 25267.3 |
| `C07_sher_Trot_5d_s0` | `fake_sherbrooke` | `Trotter_Ising_Chain` | 5 | 360 → 682 | 110 | PASS (0 sorry, 0 native_decide) | 35644.9 |
| `C08_tori_QAOA_1d_s0` | `fake_torino` | `QAOA_MaxCut_2Layer` | 1 | 215 → 289 | 22 | PASS (0 sorry, 0 native_decide) | 8248.7 |
| `C09_tori_QAOA_5d_s0` | `fake_torino` | `QAOA_MaxCut_2Layer` | 5 | 266 → 562 | 98 | PASS (0 sorry, 0 native_decide) | 22822.0 |
| `C10_tori_Clif_1d_s0` | `fake_torino` | `Clifford_T_PhaseGadget` | 1 | 101 → 99 | 13 | PASS (0 sorry, 0 native_decide) | 3397.4 |
| `C11_tori_Clif_5d_s0` | `fake_torino` | `Clifford_T_PhaseGadget` | 5 | 121 → 225 | 52 | PASS (0 sorry, 0 native_decide) | 8881.1 |
| `C12_tori_GHZ__1d_s0` | `fake_torino` | `GHZ_Entangling_Ladder` | 1 | 44 → 48 | 0 | PASS (0 sorry, 0 native_decide) | 1242.8 |
| `C13_tori_GHZ__5d_s0` | `fake_torino` | `GHZ_Entangling_Ladder` | 5 | 54 → 158 | 36 | PASS (0 sorry, 0 native_decide) | 4680.7 |
| `C14_tori_Trot_1d_s0` | `fake_torino` | `Trotter_Ising_Chain` | 1 | 306 → 377 | 25 | PASS (0 sorry, 0 native_decide) | 21093.3 |
| `C15_tori_Trot_5d_s0` | `fake_torino` | `Trotter_Ising_Chain` | 5 | 348 → 668 | 114 | PASS (0 sorry, 0 native_decide) | 23593.9 |
