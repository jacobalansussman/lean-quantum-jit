> **HISTORICAL RECORD — superseded.** Kept for provenance; do not cite. The large ratios (5x-40x) compare against a patch in which every plaquette is mis-oriented. Changing only the super-stabilizer order, which is what the Lean theorem concerns, gives 1.2x-2.1x. See `qec_dead_qubit.json`. The paper and [`results/README.md`](README.md) give the current reading.

# QEC Dead-Qubit Surgery & qLDPC Verification Results

Formal machine-checked Lean 4 verification results and independent circuit-level Monte Carlo QEC benchmarks (`stim` + `pymatching`) for Phase 2 of `lean-quantum-jit`.

**Execution Environment:** an 8-vCPU cloud VM (Intel Xeon CPU @ 2.20 GHz, 8 vCPUs, Linux 6.6.159+)
- **Lean Toolchain:** `leanprover/lean4:v4.20.0` (pure core Lean, **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, **zero compiler warnings**)
- **QEC Simulator & Decoder:** `stim 1.16.0`, `pymatching 2.4.0`, Python `3.13.18`

---

## 1. Lean 4 Formal Verification Summary

### 1.1 Module Build & Verification Timings

Measured with `lake env lean <file>` (3 consecutive runs, zero stdout/stderr warnings):

| Module | Lines | Run 1 (ms) | Run 2 (ms) | Run 3 (ms) | Median (ms) | Warnings / `sorry` |
| --- | ---: | ---: | ---: | ---: | ---: | :---: |
| `lean/QuantumJIT/Pauli.lean` | 904 | 3,566.7 | 3,473.3 | 3,511.2 | **3,511.2** | 0 / 0 |
| `lean/QuantumJIT/QEC.lean` | 573 | 18,801.0 | 18,039.6 | 18,665.3 | **18,665.3** | 0 / 0 |

Standalone single-certificate check latencies (importing pre-built `.olean`s):
- **IBM Gross Code `[[144, 12, 12]]` (146-qubit register, $2^{146} \approx 8.9 \times 10^{43}$ amplitudes):** **1,558.8 ms** (commutation + exact stabilizer extraction + hook-error verification)
- **Rotated Surface Code $d=5$ dead-qubit super-stabilizer (`SurfaceCodeD5.goodSuperSchedule_verified`, 26 qubits, all 21 fault sites × 4 local gauge elements × 2 predicates):** **7,053.7 ms**

### 1.2 Key Formalized Properties & `#print axioms` Audit

All 20 core theorems were audited with `#print axioms` on Lean 4.20.0. No theorem relies on `sorryAx`, `Lean.ofReduceBool` (`native_decide`), or `Lean.trustCompiler`:

| Theorem | Scope / Qubit Count | Result | Axioms Used |
| --- | --- | --- | --- |
| `QuantumJIT.conj_involutive_cx` | Arbitrary `n : Nat` | `CX` conjugation is an involution | `[propext, Quot.sound]` |
| `QuantumJIT.conj_preserves_commutation` | Arbitrary `n : Nat` | Every Clifford gate preserves commutation | `[propext, Classical.choice, Quot.sound]` |
| `QuantumJIT.conjCircuit_preserves_commutation` | Arbitrary `n : Nat` | Every Clifford circuit preserves commutation | `[propext, Classical.choice, Quot.sound]` |
| `QuantumJIT.conj_cx_bridge_equiv` | Arbitrary `n : Nat` | 4-CNOT bridge = direct `CX` on all Paulis | `[propext, Quot.sound]` |
| `QuantumJIT.conj_cx_swap_decomp` | Arbitrary `n : Nat` | 3-CNOT SWAP = `SWAP` on all Paulis | `[propext, Quot.sound]` |
| `QuantumJIT.conj_cx_h_conjugate_cz` | Arbitrary `n : Nat` | `H·CX·H` = `CZ` on all Paulis | `[propext, Quot.sound]` |
| `QuantumJIT.measuresStabilizer_nondestructive` | Arbitrary `n : Nat` | `measuresStabilizer` preserves all commuting observables | `[propext, Classical.choice, Quot.sound]` |
| `QuantumJIT.measuresStabilizerOn_sound` | Arbitrary `n : Nat` | $O(\lvert\text{supp}\rvert)$ check lifts to full $n$-qubit register | `[propext, Quot.sound]` |
| `SurfaceCodeD5.super_stabilizers_commute` | 26 qubits ($d=5$ + dead `(2,2)`) | Weight-6 $Z$ & $X$ super-stabilizers commute with each other & $X_L, Z_L$ | **none** |
| `SurfaceCodeD5.badSuperSchedule_measures` | 26 qubits | Clockwise perimeter `badSuperSchedule` measures `superStabZ` (`true`) | **none** |
| `SurfaceCodeD5.badSuperSchedule_fails_hook_check` | 26 qubits | `badSuperSchedule` FAILS `hookErrorFree` (`false`) & `preservesLogicalDistance` (`false`) | **none** |
| `SurfaceCodeD5.badSuperSchedule_hook_witness` | 26 qubits | Single $Z$-fault at `pos = 3` yields `{z1, z4}` (mod `gZNW`), cutting $Z_L$ weight `4 → 2` | `[propext, Quot.sound]` |
| `SurfaceCodeD5.badSuperScheduleNearest_measures_yet_hooks` | 26 qubits | Manhattan-distance schedule measures `superStabZ` yet fails hook checks even without gauge ops | **none** |
| `SurfaceCodeD5.goodSuperSchedule_verified` | 26 qubits | Gauge-aligned `goodSuperSchedule` measures `superStabZ` AND passes `hookErrorFree` & `preservesLogicalDistance` | **none** |
| `SurfaceCodeD5.badSuperScheduleX_measures_yet_hooks` | 26 qubits | Row-major `badSuperScheduleX` measures `superStabX` yet fails hook checks on horizontal $X_L$ | **none** |
| `SurfaceCodeD5.goodSuperScheduleX_verified` | 26 qubits | Gauge-aligned `goodSuperScheduleX` measures `superStabX` AND passes `hookErrorFree` & `preservesLogicalDistance` | **none** |
| `SurfaceCodeD5.bulk_plaquette_n_vs_z_order` | 26 qubits | Standard weight-4 bulk $Z$-plaquette: N-order rejected (`false`), Z-order proved (`true`) | **none** |
| `GrossCode144.gross_code_144_checks_commute` | **146 qubits** (`[[144,12,12]]` BB) | Overlapping weight-6 $X$-check `(0,0)` & $Z$-check `(3,3)` commute | `[propext, Classical.choice, Quot.sound]` |
| `GrossCode144.gross_code_144_measures` | **146 qubits** (`[[144,12,12]]` BB) | Exact 146-qubit `measuresStabilizer = true` for `badGrossX`, `goodGrossX`, `goodGrossZ` | `[propext, Quot.sound]` |
| `GrossCode144.gross_code_144_hook_verified` | **146 qubits** (`[[144,12,12]]` BB) | Block-grouped `badGrossXSchedule` rejected (`false`); L/R-interleaved `goodGrossXSchedule` proved (`true`) | **none** |

### 1.3 Why Unitary/Stabilizer-Only Checking Is Insufficient

A central result proved in `lean/QuantumJIT/QEC.lean` is that **stabilizer-extraction correctness alone cannot detect hook errors**:
- On the distance-5 rotated surface code with dead center qubit `(2, 2)` (index `12`), merging the NW and SE $Z$-plaquettes produces the weight-6 super-stabilizer $S_Z^{\text{super}} = Z_{(1,1)} Z_{(1,2)} Z_{(2,1)} Z_{(2,3)} Z_{(3,2)} Z_{(3,3)}$ with local weight-3 gauge operators $G_Z^{\text{NW}} = Z_{(1,1)} Z_{(1,2)} Z_{(2,1)}$ and $G_Z^{\text{SE}} = Z_{(2,3)} Z_{(3,2)} Z_{(3,3)}$.
- **Naive clockwise perimeter schedule** `badSuperSchedule = [z1, z3, z5, z4, z2, z0]` satisfies `measuresStabilizer anc superStabZ badSuperSchedule = true` — a stabilizer/unitary equivalence checker accepts it.
- Yet `badSuperSchedule_hook_witness` proves that a single $Z$-fault on the ancilla after step 3 propagates to $Z_{(3,2)} Z_{(2,1)} Z_{(1,1)} \equiv Z_{(1,2)} Z_{(3,2)} \pmod{G_Z^{\text{NW}}}$, hitting **two** qubits of the weight-4 logical $Z_L = Z_{(0,2)} Z_{(1,2)} Z_{(3,2)} Z_{(4,2)}$ and reducing remaining weight from `4` to `2` ($d_{\text{eff}}: 4 \to 3$).
- **Repaired gauge-aligned schedule** `goodSuperSchedule = [z0, z1, z2, z3, z4, z5]` measures the exact same stabilizer AND provably satisfies both `hookErrorFree = true` and `preservesLogicalDistance = true` across all 21 fault sites and all 4 local gauge elements.

---

## 2. Independent `Stim` + `PyMatching` Circuit-Level QEC Benchmarks

Executed via `python3 sim/qec_dead_qubit_bench.py --shots 200000` (seed `20261218`, total runtime `64.80 s`).
**Circuit-level depolarizing noise model at physical error rate $p$:**
- `DEPOLARIZE1(p)` after every Hadamard gate
- `DEPOLARIZE2(p)` after every CNOT gate
- `X_ERROR(p)` before & after ancilla `MR`, and before final transversal `M` (`Z_ERROR(p)` before `MX` in $X$-basis)
- Decoded with minimum-weight perfect matching (`pymatching.Matching.from_detector_error_model`) over $d$ syndrome-extraction rounds.

### 2.1 Exact Circuit-Level Code Distance (`stim.Circuit.shortest_graphlike_error()`)

Every single circuit compiles to a 100% deterministic detector error model (`decompose_errors=True`), and `stim` independently confirms exact effective circuit-level distances $d_{\text{eff}}$ in **both** $Z$ and $X$ memory bases:

| Code $d$ | Surgery Scope | Memory Basis | Healthy $d_{\text{eff}}$ | Dead + GOOD $d_{\text{eff}}$ (Lean PROVED) | Dead + BAD $d_{\text{eff}}$ (Lean REJECTED) | Distance Loss from Hook Errors |
| :---: | --- | :---: | :---: | :---: | :---: | :---: |
| 5 | Patch-wide | $Z$ | 5 | **4** | **2** | $-2$ (50% cut) |
| 5 | Patch-wide | $X$ | 5 | **4** | **2** | $-2$ (50% cut) |
| 6 | Patch-wide | $Z$ | 6 | **5** | **3** | $-2$ |
| 6 | Patch-wide | $X$ | 6 | **5** | **3** | $-2$ |
| 7 | Patch-wide | $Z$ | 7 | **6** | **3** | $-3$ (50% cut) |
| 7 | Patch-wide | $X$ | 7 | **6** | **3** | $-3$ (50% cut) |
| 5 | Isolated weight-6 super-stab only | $Z$ / $X$ | 5 | **4** | **3** | $-1$ |
| 6 | Isolated weight-6 super-stab only | $Z$ / $X$ | 6 | **5** ($t=2$) | **4** ($t=1$) | $-1$ (drops $O(p^3) \to O(p^2)$) |
| 7 | Isolated weight-6 super-stab only | $Z$ / $X$ | 7 | **6** | **5** | $-1$ |

### 2.2 Patch-Level Dead-Qubit Surgery Benchmark ($d = 5$ and $d = 7$, $d$ Rounds, $Z$-Memory)

Comparing (a) Healthy baseline, (b) Dead-qubit deformed patch with **GOOD** Lean-verified hook-free CNOT ordering, and (c) Dead-qubit deformed patch with **BAD** unverified CNOT ordering rejected by Lean 4:

| $d$ | Physical $p$ | Shots / Circuit | Healthy LER ($d_{\text{eff}}=d$) | Dead + GOOD LER (Lean PROVED) | Dead + BAD LER (Lean REJECTED) | LER Reduction (`BAD / GOOD`) |
| :---: | :---: | ---: | :---: | :---: | :---: | :---: |
| **5** | `0.001` | 200,000 | `5.50e-05` ± `1.66e-05` (11 fail, $d_{\text{eff}}=5$) | **`4.35e-04`** ± `4.66e-05` (87 fail, $d_{\text{eff}}=4$) | `3.97e-03` ± `1.41e-04` (793 fail, $d_{\text{eff}}=2$) | **9.11×** |
| **5** | `0.002` | 200,000 | `4.35e-04` ± `4.66e-05` (87 fail, $d_{\text{eff}}=5$) | **`1.81e-03`** ± `9.49e-05` (361 fail, $d_{\text{eff}}=4$) | `9.76e-03` ± `2.20e-04` (1,952 fail, $d_{\text{eff}}=2$) | **5.41×** |
| **5** | `0.003` | 200,000 | `1.32e-03` ± `8.10e-05` (263 fail, $d_{\text{eff}}=5$) | **`4.68e-03`** ± `1.53e-04` (935 fail, $d_{\text{eff}}=4$) | `1.71e-02` ± `2.90e-04` (3,413 fail, $d_{\text{eff}}=2$) | **3.65×** |
| **5** | `0.005` | 200,000 | `5.77e-03` ± `1.69e-04` (1,153 fail, $d_{\text{eff}}=5$) | **`1.47e-02`** ± `2.69e-04` (2,943 fail, $d_{\text{eff}}=4$) | `3.90e-02` ± `4.33e-04` (7,792 fail, $d_{\text{eff}}=2$) | **2.65×** |
| **7** | `0.001` | 800,000 | `1.25e-06` ± `1.25e-06` (1 fail, $d_{\text{eff}}=7$) | **`2.25e-05`** ± `5.30e-06` (18 fail, $d_{\text{eff}}=6$) | `4.21e-04` ± `2.29e-05` (337 fail, $d_{\text{eff}}=3$) | **18.72×** |
| **7** | `0.002` | 400,000 | `8.00e-05` ± `1.41e-05` (32 fail, $d_{\text{eff}}=7$) | **`2.68e-04`** ± `2.59e-05` (107 fail, $d_{\text{eff}}=6$) | `2.23e-03` ± `7.45e-05` (891 fail, $d_{\text{eff}}=3$) | **8.33×** |
| **7** | `0.003` | 200,000 | `3.90e-04` ± `4.42e-05` (78 fail, $d_{\text{eff}}=7$) | **`1.07e-03`** ± `7.29e-05` (213 fail, $d_{\text{eff}}=6$) | `6.17e-03` ± `1.75e-04` (1,234 fail, $d_{\text{eff}}=3$) | **5.79×** |
| **7** | `0.005` | 200,000 | `3.51e-03` ± `1.32e-04` (702 fail, $d_{\text{eff}}=7$) | **`6.23e-03`** ± `1.76e-04` (1,246 fail, $d_{\text{eff}}=6$) | `2.23e-02` ± `3.30e-04` (4,453 fail, $d_{\text{eff}}=3$) | **3.57×** |

### 2.3 Isolated Single Weight-6 Super-Stabilizer Ablation ($d = 6$, 6 Rounds, $Z$-Memory)

Holding **every** healthy bulk/boundary plaquette fixed at its optimal hook-free N/Z order and changing **only** the merged weight-6 super-stabilizer CNOT schedule between Lean-rejected (`badSuperSchedule` / `badSuperScheduleX`) and Lean-proved (`goodSuperSchedule` / `goodSuperScheduleX`). On $d = 6$, this single misordered super-stabilizer drops $d_{\text{eff}}$ from $5 \to 4$ (reducing fault-tolerance order $t = \lfloor (d_{\text{eff}}-1)/2 \rfloor$ from $2$ to $1$):

| $d$ | Physical $p$ | Shots / Circuit | Healthy LER ($d_{\text{eff}}=6$) | Dead + GOOD LER ($d_{\text{eff}}=5, t=2$) | Dead + BAD LER ($d_{\text{eff}}=4, t=1$) | Penalty (`BAD / GOOD`) |
| :---: | :---: | ---: | :---: | :---: | :---: | :---: |
| **6** | `0.001` | 800,000 | `2.50e-05` ± `5.59e-06` (20 fail) | **`7.63e-05`** ± `9.76e-06` (61 fail) | `1.09e-04` ± `1.17e-05` (87 fail) | **1.43×** |
| **6** | `0.002` | 400,000 | `2.78e-04` ± `2.63e-05` (111 fail) | **`5.13e-04`** ± `3.58e-05` (205 fail) | `7.60e-04` ± `4.36e-05` (304 fail) | **1.48×** |
| **6** | `0.003` | 200,000 | `9.35e-04` ± `6.83e-05` (187 fail) | **`1.68e-03`** ± `9.16e-05` (336 fail) | `2.35e-03` ± `1.08e-04` (470 fail) | **1.40×** |
| **6** | `0.005` | 200,000 | `5.21e-03` ± `1.61e-04` (1,042 fail) | **`9.09e-03`** ± `2.12e-04` (1,817 fail) | `1.06e-02` ± `2.29e-04` (2,114 fail) | **1.16×** |

---

## 3. Reproducibility

```bash
# 1. Verify pure-core Lean 4 proofs (zero Mathlib, zero sorry, zero warnings)
cd lean
lake build QuantumJIT.Pauli QuantumJIT.QEC

# 2. Reproduce full Stim + PyMatching circuit-level QEC benchmarks
python3 sim/qec_dead_qubit_bench.py --shots 200000 --seed 20261218
```
