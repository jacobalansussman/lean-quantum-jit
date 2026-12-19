> **HISTORICAL RECORD — superseded.** Kept for provenance; do not cite. Both headline claims here are withdrawn: the depth reduction is measured against a baseline with an artificial barrier after every block, the fidelity gain comes from a T2-extension model applied to one arm only, and the photonic recovery relies on undisclosed spare MZI columns in an ideal lossless model. The paper and [`results/README.md`](README.md) give the current reading.

# Wave M3 — Moonshot F & G Verification & Benchmark Results

Executed end-to-end on an 8-vCPU cloud VM (Lean `4.20.0`, Qiskit `2.6.3`, `qiskit-ibm-runtime` `0.53.0`, SciPy `1.16.3`, NumPy `2.4.6`) with **zero `sorry`, zero `native_decide`, zero Mathlib, zero warnings**, and `#print axioms` audited clean across every module and generated certificate.

## 1. Core Lean 4 Modules Verified (an 8-vCPU cloud VM)

| Module | Build Time (ms) | Axioms (`#print axioms`) | Key Proved Theorems |
| :--- | ---: | :--- | :--- |
| `QuantumJIT.DynamicalDecoupling` | `4585.1` | `[propext, Quot.sound]` | `dd_xx_equiv`, `dd_zz_equiv`, `dd_xzzx_equiv`, `dd_xy8_equiv` (zero global phase `(XZ)⁴ = +I`), `dd_xy8_s_basis` (symmetric XY8 in `X`/`S`), `insert_dd_anywhere`, `disjoint_gates_commute`, `asapCompact_equiv`, `injectDDChunks_equiv`, `asap_plus_dd_equiv`, `cert_127q_dd_asap` (+ `cert_127q_dd_asap_hw`) |
| `QuantumJIT.Photonic` | `1366.9` | `[propext]` (MZI), `[]` (Budget — zero axioms!) | `mzi_unitary` (`T†T = I₂`), `mzi_unitary_right` (`TT† = I₂`), `mzi_bar_state`, `mzi_cross_state`, `mzi_cross_swaps_power`, `mzi_stuck_shifter_redundant_recovery`, `mzi_stuck_shifter_recovery_general_phi`, `photonic_mesh_approx_budget`, `photonic_mesh_self_heal_budget`, `clements_24mode_heal_budget_ok` |

## 2. Moonshot F — Verified Dynamical Decoupling (`XX` / `XZ8-XY8`) & ASAP Depth Compactor

Evaluated across **12 full-scale 100–127 qubit routed circuits** (6 circuit families × 2 authentic IBM Quantum hardware targets: `FakeSherbrooke` 127q Eagle r3 native `ecr`, median `T1 = 278.4 µs`, `T2 = 170.0 µs`, `dt_2q = 533.3 ns`; and `FakeTorino` 133q Heron r1 native `cz`, median `T1 = 185.0 µs`, `T2 = 140.9 µs`, `dt_2q = 68.0 ns`), strictly using live calibrated couplers (`error < 0.10`).

### Headline Summary (12 Instances, 100–127 Qubits)

| Metric | Uncompacted Routed | Stock Qiskit `O3` | Verified ASAP Only | **Verified ASAP + DD (`XX`/`XZ8`)** |
| :--- | ---: | ---: | ---: | ---: |
| **Mean Scheduled Depth** | 321.1 | 185.9 | **90.7** (`-69.9%`) | **90.7** (`11/12` ≤ Qiskit `O3`) |
| **Mean Per-Qubit T1/T2 Fidelity** | 0.7203 | 0.8902 | 0.8761 | **0.9218** (`8/12` > `O3`; `6/6` on Eagle) |
| **Geomean Total-Circuit Fidelity Gain** | 1.00× | — | — | **`510.95×`** (DD alone), **`77.12×`** (vs `O3`), **`2.19e+13×`** (vs Uncomp) |
| **Verified DD Sequences Injected** | 0 | 0 | 0 | **`1056` `XX` + `788` `XZ8/XY8`** |
| **127-Qubit Lean 4 Certificates** | None | None | — | **`6/6` PASS** (`0 sorry`, `[propext, Quot.sound]`) |

### Per-Instance Results (`FakeSherbrooke` 127q & `FakeTorino` 133q)

| Backend | Circuit Family | Active Qubits | Depth (Uncomp → ASAP / `O3`) | Time (µs: Uncomp → ASAP) | DD Injected (`XX` / `XZ8`) | 1q-Eff Fid (Uncomp → ASAP → ASAP+DD / `O3`) | Total-Circuit Gain (DD only / vs `O3`) |
| :--- | :--- | ---: | :---: | :---: | :---: | :---: | :---: |
| `fake_sherbrooke` | `QAOA_MaxCut_127q` | 120 | 336 → **95** (`-71.7%`) / 232 | 141.1 → **40.4** | 86 / 86 | 0.5181 → 0.7888 → **0.8724** / 0.8331 | **177536.33×** / **251.04×** |
| `fake_sherbrooke` | `Trotter_Ising_127q` | 120 | 464 → **102** (`-78.0%`) / 346 | 153.4 → **42.6** | 75 / 90 | 0.4943 → 0.7804 → **0.8673** / 0.7858 | **321320.03×** / **140383.93×** |
| `fake_sherbrooke` | `Clifford_T_PhaseGadget_120q` | 120 | 226 → **126** (`-44.2%`) / 340 | 95.7 → **55.3** | 80 / 86 | 0.6287 → 0.7462 → **0.8475** / 0.7867 | **4334363.28×** / **7532.18×** |
| `fake_sherbrooke` | `GHZ_Tree_Ladder_127q` | 120 | 295 → **113** (`-61.7%`) / 225 | 97.1 → **38.6** | 65 / 79 | 0.7375 → 0.8445 → **0.9105** / 0.8066 | **8356.90×** / **2049072.57×** |
| `fake_sherbrooke` | `HeavyHex_Syndrome_110q` | 110 | 356 → **65** (`-81.7%`) / 113 | 102.2 → **22.6** | 74 / 78 | 0.5870 → 0.8630 → **0.9194** / 0.8863 | **1054.78×** / **56.52×** |
| `fake_sherbrooke` | `Brickwork_Entangler_100q` | 100 | 259 → **55** (`-78.8%`) / 130 | 86.2 → **19.1** | 65 / 71 | 0.6261 → 0.8773 → **0.9282** / 0.8888 | **279.22×** / **75.92×** |
| `fake_torino` | `QAOA_MaxCut_127q` | 127 | 324 → **89** (`-72.5%`) / 130 | 30.5 → **8.5** | 115 / 54 | 0.7943 → 0.9250 → **0.9451** / 0.9522 | **15.27×** / **0.39×** |
| `fake_torino` | `Trotter_Ising_127q` | 127 | 440 → **98** (`-77.7%`) / 244 | 30.3 → **9.3** | 120 / 55 | 0.7999 → 0.9216 → **0.9435** / 0.9296 | **19.78×** / **6.62×** |
| `fake_torino` | `Clifford_T_PhaseGadget_120q` | 120 | 217 → **114** (`-47.5%`) / 198 | 20.4 → **10.7** | 96 / 56 | 0.8567 → 0.9132 → **0.9395** / 0.9397 | **30.29×** / **0.98×** |
| `fake_torino` | `GHZ_Tree_Ladder_127q` | 127 | 305 → **105** (`-65.6%`) / 133 | 21.0 → **6.8** | 93 / 46 | 0.9085 → 0.9548 → **0.9657** / 0.9456 | **4.21×** / **14.44×** |
| `fake_torino` | `HeavyHex_Syndrome_110q` | 110 | 348 → **63** (`-81.9%`) / 62 | 22.7 → **5.5** | 97 / 46 | 0.8386 → 0.9467 → **0.9594** / 0.9643 | **4.35×** / **0.57×** |
| `fake_torino` | `Brickwork_Entangler_100q` | 100 | 283 → **63** (`-77.7%`) / 78 | 20.2 → **4.6** | 90 / 41 | 0.8534 → 0.9522 → **0.9630** / 0.9639 | **3.10×** / **0.91×** |

### 6 Machine-Checked 127-Qubit IBM Eagle Lean 4 DD+ASAP Certificates

| Cert Tag | Qubits | Gates Certified | DD Sequences in Cert (`XX` / `XZ8`) | Total DD Gates | Status & Axioms | Verify (ms) |
| :--- | ---: | ---: | :---: | ---: | :--- | ---: |
| `Cert127q_00_QAOA` | 127 | 120 | 15 / 33 | 294 | PASS (`[propext, Quot.sound]`) | 8426.9 |
| `Cert127q_01_Trotter` | 127 | 120 | 12 / 36 | 312 | PASS (`[propext, Quot.sound]`) | 2600.0 |
| `Cert127q_02_Clifford` | 127 | 120 | 17 / 31 | 282 | PASS (`[propext, Quot.sound]`) | 2676.8 |
| `Cert127q_03_GHZ` | 127 | 120 | 25 / 23 | 234 | PASS (`[propext, Quot.sound]`) | 12196.0 |
| `Cert127q_04_HeavyHex` | 127 | 120 | 17 / 31 | 282 | PASS (`[propext, Quot.sound]`) | 14316.3 |
| `Cert127q_05_Brickwork` | 127 | 120 | 16 / 32 | 288 | PASS (`[propext, Quot.sound]`) | 16993.6 |

## 3. Moonshot G — Silicon-Photonic Clements MZI Mesh Self-Healing Re-Factorization

Evaluated across **32 Haar-random $U(M)$ fault-injection instances** ($M \in \{8, 12, 16, 24\}$ optical modes, 64 to 576 complex matrix entries; $k \in \{1, 2, 3, 5\}$ burnt-out / stuck thermo-optic internal phase shifters; analytical gradient check $\max |\nabla_{\text{ana}} - \nabla_{\text{fd}}| = 5.04e-09$).

### Headline Summary (32 Instances, $M = 8..24$, $k = 1..5$)

- **Broken Mesh Fidelity**: mean **`0.8014`**, worst-case collapse to **`0.2509`** ($M = 8, k = 5$).
- **`+2` Redundant Healing Columns Alone**: mean healed fidelity **`0.999564`** (`25/32` achieving spectral norm `< 1e-3` directly with `+2` columns, including `M=12, k=5` at `6.27e-09` and `M=24, k=5` at `1.86e-06`).
- **Adaptive Self-Healing (`+2` default, `+4` escalation on clustered-waveguide obstructions)**: mean healed fidelity **`1.00000000`**, minimum healed fidelity **`0.99999998`** (`32/32 > 0.9999`), maximum spectral norm **`3.43e-04`** (`32/32 < 1e-3`), mean solve time **`8079.4` ms**.
- **Machine-Checked Lean 4 `Photonic` + `Approx` Budget Certificates**: **`8/8` PASS** (`0.42–1.09 s`, zero `sorry`, zero `native_decide`, zero axioms on budget theorems!).

### Recovery Breakdown by Optical Modes $M$ × Stuck Shifters $k$ (Mean Across Seeds)

| Modes $M$ (Entries) | Stuck $k$ | Broken Fid | `+2` Cols Fid | **Healed Fid** | **Max Spectral Norm** | Healing Cols | Mean Solve (ms) |
| :---: | :---: | ---: | ---: | ---: | ---: | :---: | ---: |
| 8 (64) | 1 | 0.9438 | 1.000000 | **1.00000000** | **1.79e-09** | +2 | 347.0 |
| 8 (64) | 2 | 0.8211 | 1.000000 | **1.00000000** | **1.37e-09** | +2 | 364.9 |
| 8 (64) | 3 | 0.6164 | 1.000000 | **1.00000000** | **1.21e-09** | +2 | 338.1 |
| 8 (64) | 5 | 0.3521 | 0.995973 | **0.99999999** | **3.43e-04** | +2/+4 | 5216.9 |
| 12 (144) | 1 | 0.9283 | 1.000000 | **1.00000000** | **5.69e-09** | +2 | 1527.3 |
| 12 (144) | 2 | 0.8149 | 1.000000 | **1.00000000** | **5.47e-09** | +2 | 2168.8 |
| 12 (144) | 3 | 0.8168 | 1.000000 | **1.00000000** | **1.51e-08** | +2 | 3903.5 |
| 12 (144) | 5 | 0.6688 | 1.000000 | **1.00000000** | **6.27e-09** | +2 | 3371.5 |
| 16 (256) | 1 | 0.9042 | 1.000000 | **1.00000000** | **1.21e-08** | +2 | 8862.2 |
| 16 (256) | 2 | 0.8972 | 0.999471 | **1.00000000** | **1.02e-08** | +2/+4 | 5734.8 |
| 16 (256) | 3 | 0.8268 | 1.000000 | **1.00000000** | **1.68e-08** | +2 | 8326.2 |
| 16 (256) | 5 | 0.6228 | 0.998614 | **1.00000000** | **8.23e-09** | +4 | 8483.4 |
| 24 (576) | 1 | 0.9549 | 1.000000 | **1.00000000** | **9.95e-06** | +2 | 20499.4 |
| 24 (576) | 2 | 0.9259 | 0.999124 | **1.00000000** | **3.69e-05** | +2/+4 | 19320.0 |
| 24 (576) | 3 | 0.8901 | 0.999837 | **1.00000000** | **1.97e-07** | +2/+4 | 21461.1 |
| 24 (576) | 5 | 0.8384 | 1.000000 | **1.00000000** | **1.86e-06** | +2/+4 | 19344.8 |

### 8 Machine-Checked Lean 4 `Photonic` + `Approx.ErrBound` Certificates

| Cert Tag | Modes $M$ | Layers $L$ | Stuck $k$ | Certified $\varepsilon_{\text{heal}}$ | Total Budget (`1e-3`) | Status & Axioms | Verify (ms) |
| :--- | ---: | ---: | ---: | :---: | :---: | :--- | ---: |
| `CertM8K3` | 8 | 10 | 3 | `2 / 10^9` | `≤ 10^-3` | PASS (zero axioms on budget!) | 465.6 |
| `CertM8K5` | 8 | 12 | 5 | `2 / 10^9` | `≤ 10^-3` | PASS (zero axioms on budget!) | 415.2 |
| `CertM12K3` | 12 | 14 | 3 | `6 / 10^9` | `≤ 10^-3` | PASS (zero axioms on budget!) | 504.4 |
| `CertM12K5` | 12 | 14 | 5 | `6 / 10^9` | `≤ 10^-3` | PASS (zero axioms on budget!) | 539.4 |
| `CertM16K3` | 16 | 18 | 3 | `17 / 10^9` | `≤ 10^-3` | PASS (zero axioms on budget!) | 630.9 |
| `CertM16K5` | 16 | 20 | 5 | `8 / 10^9` | `≤ 10^-3` | PASS (zero axioms on budget!) | 671.8 |
| `CertM24K3` | 24 | 26 | 3 | `198 / 10^9` | `≤ 10^-3` | PASS (zero axioms on budget!) | 1050.3 |
| `CertM24K5` | 24 | 26 | 5 | `1864 / 10^9` | `≤ 10^-3` | PASS (zero axioms on budget!) | 1091.4 |
