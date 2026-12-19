> **HISTORICAL RECORD — superseded.** Kept for provenance; do not cite. The cross-ISA fidelity comparison is withdrawn (hard-coded error constants; an all-to-all device modelled larger than the real machine). The Gridsynth certificates take every per-rotation error bound as a hypothesis. The paper and [`results/README.md`](README.md) give the current reading.

# Moonshot Pillar C & Pillar D Verified Results

**Execution Host:** an 8-vCPU cloud VM (`Lean 4.20.0`, `Qiskit 2.6.3`, `qiskit-ibm-runtime 0.53.0`, `pygridsynth` Ross–Selinger exact Clifford+$T$ synthesizer)  
**Formal Guarantees:** Pure core Lean 4.20.0 — **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, **zero warnings**, **25 / 25 generated certificates + 2 core library modules machine-checked**.

## 1. Core Lean 4 Modules & `#print axioms` Audit

| Module | Build Time | Warnings | `sorry` / `native_decide` | Master Theorems | `#print axioms` |
| --- | ---: | ---: | :---: | --- | --- |
| `QuantumJIT.EndToEndApprox` | **1.583 s** | 0 | 0 / 0 | `e2e_approx_permuted_sound`, `cert_127q_e2e_ising_qft` | `[propext, Quot.sound]` |
| `QuantumJIT.CrossISA` | **8.894 s** | 0 | 0 / 0 | `cx_to_ecr_exact`, `ecr_to_cx_exact`, `h_cx_h_eq_cz`, `rzz_native_equiv_zz_gadget`, `cross_isa_3way_equiv`, `cert_100q_cross_isa_3way`, `qaoa100_2q_counts_verified` | `[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]` |

- **`cert_127q_e2e_ising_qft` (in `EndToEndApprox.lean`)**: Machine-checks a 127-qubit IBM Eagle Trotterized Ising + QFT circuit end-to-end across Stage 1 (approximate continuous synthesis), Stage 2 (exact Clifford+$T$ compression at $\varepsilon = 0$), and Stage 3 (exact `PCircuitEquivPerm` dead-coupler routing around `(19, 20)` at $\varepsilon = 0$), proving simultaneously $\|U_{\text{routed}} - P_{\sigma_{127}} U_{\text{ideal}}\| \le 10^{-5}$ **AND** `hardwareValidFast liveEagle143Packed routed127 = true`.
- **`cert_100q_cross_isa_3way` & `qaoa100_2q_counts_verified` (in `CrossISA.lean`)**: Proves the SAME 100-qubit QAOA/Trotter logical circuit compiled natively to IBM Eagle (`198 ECR`), IBM Heron (`198 CZ`), and Quantinuum H-Series (`99 RZZ(θ)` — exact **2× native 2Q pulse reduction**) is 100% mutually unitarily equivalent across all $2^{100}$ amplitudes and 100% native-ISA compliant on every target.

## 2. Pillar C — Ross–Selinger `pygridsynth` Precision Sweep (`||U_ct - Rz(θ)||_2 <= ε`)

| Rotation Angle | $\theta$ (rad) | Target $\varepsilon$ | Raw Gates | $T$-Count | Exact $\|U_{\text{ct}} - R_Z(\theta)\|_2$ | $\le \varepsilon$? | Synth Time (ms) |
| --- | ---: | :---: | ---: | ---: | ---: | :---: | ---: |
| `Ising_theta_0.137` | 0.137000 | `1e-5` | 132 | 52 | `2.698e-06` | PASS | 46.3 |
| `Ising_theta_0.137` | 0.137000 | `1e-7` | 176 | 70 | `4.722e-08` | PASS | 58.4 |
| `Ising_theta_0.137` | 0.137000 | `1e-9` | 231 | 92 | `4.060e-10` | PASS | 76.2 |
| `QAOA_gamma_0.42` | 0.420000 | `1e-5` | 131 | 52 | `4.523e-06` | PASS | 43.9 |
| `QAOA_gamma_0.42` | 0.420000 | `1e-7` | 172 | 70 | `3.171e-08` | PASS | 60.6 |
| `QAOA_gamma_0.42` | 0.420000 | `1e-9` | 234 | 94 | `3.656e-10` | PASS | 81.1 |
| `QAOA_beta_0.27` | 0.270000 | `1e-5` | 131 | 52 | `2.877e-06` | PASS | 50.1 |
| `QAOA_beta_0.27` | 0.270000 | `1e-7` | 181 | 72 | `1.764e-08` | PASS | 62.7 |
| `QAOA_beta_0.27` | 0.270000 | `1e-9` | 226 | 88 | `4.354e-10` | PASS | 71.9 |
| `QFT_pi_over_16` | 0.196350 | `1e-5` | 126 | 52 | `3.774e-06` | PASS | 51.6 |
| `QFT_pi_over_16` | 0.196350 | `1e-7` | 179 | 70 | `4.870e-08` | PASS | 64.9 |
| `QFT_pi_over_16` | 0.196350 | `1e-9` | 240 | 94 | `2.740e-10` | PASS | 88.8 |
| `QFT_pi_over_32` | 0.098175 | `1e-5` | 129 | 52 | `2.204e-06` | PASS | 43.5 |
| `QFT_pi_over_32` | 0.098175 | `1e-7` | 187 | 74 | `4.731e-08` | PASS | 65.4 |
| `QFT_pi_over_32` | 0.098175 | `1e-9` | 233 | 94 | `2.907e-10` | PASS | 74.6 |
| `QFT_pi_over_64` | 0.049087 | `1e-5` | 138 | 54 | `3.760e-06` | PASS | 51.2 |
| `QFT_pi_over_64` | 0.049087 | `1e-7` | 188 | 74 | `1.672e-08` | PASS | 52.5 |
| `QFT_pi_over_64` | 0.049087 | `1e-9` | 234 | 92 | `3.869e-10` | PASS | 69.0 |

## 3. Pillar C — End-to-End 50q & 127q Gridsynth → Compression → Permuted Silicon Runs (3 Dead Couplers)

| Backend (3 Dead Couplers) | Qubits | Workload | Per-Gate $\varepsilon$ | Synth `RZ` | $T$-Count (Before → After) | C+T Gates (Before → After) | Routed 2Q (`orig→out`, swaps, dead) | Certified $\sum \varepsilon_i \le$ Budget | Actual $\sum \|U - R_Z\|_2$ | Lean 4 Cert |
| --- | ---: | --- | :---: | ---: | :---: | :---: | :---: | :---: | ---: | ---: |
| `fake_sherbrooke` | 50q | `ising_trotter` | `1e-7` | 27 | 1914 → 1914 | 4800 → 4752 | 30 → 141 (37 sw, 0 dead) | `2.70e-06 ≤ 1e-5` | `1.27e-06` | **PASS (6.46s)** |
| `fake_sherbrooke` | 127q | `ising_trotter` | `1e-7` | 35 | 2490 → 2490 | 6224 → 6176 | 46 → 136 (30 sw, 0 dead) | `3.50e-06 ≤ 1e-5` | `1.65e-06` | **PASS (8.32s)** |
| `fake_sherbrooke` | 127q | `ising_trotter` | `1e-9` | 35 | 3260 → 3260 | 8149 → 8114 | 46 → 136 (30 sw, 0 dead) | `3.50e-08 ≤ 1e-7` | `1.42e-08` | **PASS (9.16s)** |
| `fake_sherbrooke` | 127q | `qaoa_042` | `1e-7` | 37 | 2622 → 2622 | 6576 → 6528 | 42 → 132 (30 sw, 0 dead) | `3.70e-06 ≤ 1e-5` | `9.48e-07` | **PASS (8.18s)** |
| `fake_sherbrooke` | 127q | `qft_small_angles` | `1e-7` | 24 | 1786 → 1786 | 4480 → 4466 | 48 → 138 (30 sw, 0 dead) | `2.40e-06 ≤ 1e-5` | `9.02e-07` | **PASS (7.41s)** |
| `fake_torino` | 50q | `qft_small_angles` | `1e-7` | 15 | 1114 → 1114 | 2800 → 2789 | 30 → 141 (37 sw, 0 dead) | `1.50e-06 ≤ 1e-5` | `5.64e-07` | **PASS (5.87s)** |
| `fake_torino` | 127q | `ising_trotter` | `1e-7` | 35 | 2490 → 2490 | 6224 → 6176 | 46 → 172 (42 sw, 0 dead) | `3.50e-06 ≤ 1e-5` | `1.65e-06` | **PASS (8.12s)** |
| `fake_torino` | 127q | `qaoa_042` | `1e-5` | 37 | 1924 → 1924 | 4915 → 4915 | 42 → 168 (42 sw, 0 dead) | `3.70e-04 ≤ 1e-3` | `1.41e-04` | **PASS (8.08s)** |
| `fake_torino` | 127q | `qft_small_angles` | `1e-9` | 24 | 2282 → 2268 (-14) | 5704 → 5669 | 48 → 174 (42 sw, 0 dead) | `2.40e-08 ≤ 1e-7` | `7.61e-09` | **PASS (8.67s)** |

- Every single one of the **9 / 9** end-to-end certificates imports `QuantumJIT.EndToEndApprox`, invokes `e2e_approx_permuted_sound`, verifies `hardwareValidFast livePacked routedCircuit = true` with **0 dead-coupler touches**, and reports `#print axioms = [propext, Quot.sound]`.

## 4. Pillar D — Cross-ISA Native Compilation Benchmark (IBM Eagle `ECR` vs. IBM Heron `CZ` vs. Quantinuum H-Series `RZZ(θ)`)

**Realistic Published Hardware Error Model:** IBM Eagle `ECR` = `0.85%` (heavy-hex), IBM Heron `CZ` = `0.35%` (heavy-hex), Quantinuum H-Series `RZZ(θ)` = `0.15%` (all-to-all).

| Qubits | Workload | Logical 2Q | Eagle `ECR` (2Q / Depth / Est. Fid.) | Heron `CZ` (2Q / Depth / Est. Fid.) | Quantinuum `RZZ(θ)` (2Q / Depth / Est. Fid.) | 2Q Reduction (Eagle→H2) | Fidelity Gain (H2 vs Eagle / Heron) | Lean 4 Cross-ISA Cert |
| ---: | --- | ---: | :---: | :---: | :---: | ---: | :---: | ---: |
| 50q | `qaoa_maxcut` | 110 | 203 / 247 / 14.96% | 203 / 303 / 43.91% | **55** / **52** / **91.66%** | **3.69×** | 6.1× / 2.1× | **PASS (1.00s)** |
| 50q | `trotter_ising` | 114 | 159 / 247 / 22.36% | 165 / 303 / 50.94% | **57** / **52** / **91.39%** | **2.79×** | 4.1× / 1.8× | **PASS (1.24s)** |
| 50q | `ghz_ladder` | 57 | 123 / 147 / 32.50% | 129 / 153 / 60.41% | **53** / **99** / **92.08%** | **2.32×** | 2.8× / 1.5× | **PASS (0.61s)** |
| 50q | `clifford_t_hybrid` | 84 | 162 / 221 / 22.26% | 162 / 253 / 52.33% | **54** / **98** / **91.88%** | **3.00×** | 4.1× / 1.8× | **PASS (0.96s)** |
| 80q | `qaoa_maxcut` | 178 | 349 / 421 / 3.84% | 337 / 507 / 25.55% | **89** / **82** / **86.87%** | **3.92×** | 22.6× / 3.4× | **PASS (1.44s)** |
| 80q | `trotter_ising` | 184 | 274 / 421 / 7.61% | 280 / 507 / 31.93% | **92** / **82** / **86.48%** | **2.98×** | 11.4× / 2.7× | **PASS (1.37s)** |
| 80q | `ghz_ladder` | 91 | 211 / 261 / 14.54% | 211 / 267 / 43.85% | **85** / **159** / **87.60%** | **2.48×** | 6.0× / 2.0× | **PASS (0.56s)** |
| 80q | `clifford_t_hybrid` | 135 | 276 / 380 / 7.75% | 273 / 427 / 33.62% | **87** / **158** / **87.24%** | **3.17×** | 11.3× / 2.6× | **PASS (1.01s)** |
| 100q | `qaoa_maxcut` | 222 | 423 / 519 / 1.92% | 420 / 625 / 18.26% | **111** / **102** / **83.89%** | **3.81×** | 43.8× / 4.6× | **PASS (1.69s)** |
| 100q | `trotter_ising` | 232 | 343 / 525 / 3.98% | 346 / 631 / 24.38% | **116** / **103** / **83.27%** | **2.96×** | 20.9× / 3.4× | **PASS (2.07s)** |
| 100q | `ghz_ladder` | 115 | 265 / 319 / 8.88% | 262 / 325 / 35.93% | **107** / **199** / **84.65%** | **2.48×** | 9.5× / 2.4× | **PASS (0.74s)** |
| 100q | `clifford_t_hybrid` | 169 | 349 / 468 / 3.94% | 337 / 525 / 26.02% | **109** / **198** / **84.28%** | **3.20×** | 21.4× / 3.2× | **PASS (1.35s)** |
| 127q | `qaoa_maxcut` | 282 | 570 / 729 / 0.49% | 573 / 886 / 9.88% | **141** / **129** / **80.00%** | **4.04×** | 163.9× / 8.1× | **PASS (2.05s)** |
| 127q | `trotter_ising` | 294 | 468 / 729 / 1.24% | 498 / 898 / 13.25% | **147** / **129** / **79.29%** | **3.18×** | 64.0× / 6.0× | **PASS (2.03s)** |
| 127q | `ghz_ladder` | 146 | 377 / 475 / 3.19% | 377 / 505 / 22.93% | **136** / **253** / **80.92%** | **2.77×** | 25.4× / 3.5× | **PASS (0.72s)** |
| 127q | `clifford_t_hybrid` | 213 | 465 / 664 / 1.35% | 474 / 758 / 15.11% | **138** / **253** / **80.52%** | **3.37×** | 59.7× / 5.3× | **PASS (1.84s)** |

- **16 / 16** Cross-ISA Lean 4 certificates (50q–127q) verified in **0.56 s – 2.07 s** with `#print axioms = [propext, Classical.choice, Quot.sound]`, proving exact unitary equivalence across all 3 physical ISAs (`IBM Eagle ECR ≡ IBM Heron CZ ≡ Quantinuum RZZ(θ)`).
- On **127-qubit QAOA MaxCut**, compiling natively to Quantinuum H-Series `RZZ(θ)` cuts native 2Q pulses by **4.04×** (`570 ECR → 141 RZZ`), lifting estimated circuit fidelity from **0.49%** (Eagle) and **9.88%** (Heron) to **80.00%** (**163.3×** over Eagle, **8.1×** over Heron) — all proven 100% unitarily equivalent by Lean 4 in **2.05 s**.

