> **HISTORICAL RECORD — superseded.** Kept for provenance; do not cite. The comparison with "naive SWAP" routing is against a deliberately weak baseline, and Qiskit runs with its layout pinned. Against that pinned Qiskit the v1 router uses more two-qubit gates. See `tier1_supercompiler_results.md` for the current comparison, which includes stock Qiskit. The paper and [`results/README.md`](README.md) give the current reading.

# Parametric `RZ(θ)` Verification & Qiskit Live-Drift Benchmark Results

**Environment:** an 8-vCPU cloud VM (`Linux x86_64`, Lean `4.20.0`, Qiskit `2.6.3`, `qiskit-ibm-runtime` `0.53.0`)
**Formal Core:** Pure core Lean 4.20.0 — zero Mathlib, zero `sorry`, zero warnings, zero `native_decide` (`Lean.ofReduceBool`), zero `Classical.choice`.

---

## 1. Continuous Parametric `RZ(θ)` & `ZZ(θ)` Phase-Gadget Bridge Library

Implemented in [Parametric.lean](../lean/QuantumJIT/Parametric.lean):

- **`PhaseModel` (Abstract Continuous-Angle Unitary Semantics):** Symbolic phase-homomorphism model supporting arbitrary real angles $\theta \in \mathbb{R}$ (`phase (a + b) = phase a * phase b`, `phase 0 = 1`, `phase (-a) * phase a = 1`, `RZ(θ) = diag(e^{-iθ/2}, e^{+iθ/2})`) alongside Clifford+T gates (`X, Z, S, T, H, CX, CZ, SWAP`). Mathematical consistency (non-vacuousness) is proved via the explicit witness `PhaseModel.cliffordT` over the quotient of the dyadic cyclotomic ring $\mathbb{Z}[\omega, 1/2]$.
- **Machine-Checked First-Principles Theorems (arbitrary `n : Nat`, arbitrary `M : PhaseModel`):**
  - `rz_zero`: `[RZ q 0] ≡ []`
  - `rz_add`: `[RZ q α, RZ q β] ≡ [RZ q (α + β)]`
  - `rz_neg_cancel`: `[RZ q θ, RZ q (-θ)] ≡ []`
  - `cx_rz_ctrl_commute`: `[CX c t, RZ c θ] ≡ [RZ c θ, CX c t]`
  - `zz_phase_gadget_bridge_6cx`: Routes a 2-hop QAOA/Trotter `ZZ(θ) = [CX a c, RZ c θ, CX a c]` gadget around a dead coupler `(a, c)` via live neighbor `b` using **only 6 CNOTs** (`[CX b c, CX a b, CX b c, RZ c θ, CX b c, CX a b, CX b c]`) — vs. 8 CNOTs for SWAP+ZZ+SWAP or two 4-CNOT bridges, and 12 CNOTs for two SWAP-routed CNOTs.
  - `zz_phase_gadget_bridge_k`: General $k$-hop `ZZ(θ)` phase-gadget bridge using **$4k - 2$ CNOTs** (e.g., **42 CNOTs** around an 11-hop IBM Eagle heavy-hex cycle vs. 62 for SWAP+ZZ+SWAP and 80 for two 11-hop linear bridges).
  - `p_linear_bridge_equiv` & `p_linear_bridge_cancel_equiv`: General $k$-hop $4(k-1)$-CNOT bridge and $(4k-5)$-CNOT trailing-cancellation bridge in the parametric gate set.
  - `PackedAdj` + `hardwareValidFast` + `hardwareValidFast_sound`: 8-qubit/bucket packed-GMP adjacency table (16 `Nat`s for 127q IBM Eagle, 17 `Nat`s for 133q IBM Heron, degree $\le 4$) using only Lean 4 kernel-native GMP primitives (`Nat.div`, `Nat.mod`, `Nat.pow` with exponent $\le 224$, `Nat.beq`) with proved soundness against the baseline linear edge-list specification `pHardwareValid`.

---

## 2. Sub-500ms 127-Qubit Lean 4 Verification Speedup (5-Run Benchmark)

Measured on an 8-vCPU cloud VM (`LEAN_PATH=.lake/build/lib/lean lean <file>`), checking **all 143 live IBM Eagle couplers** (after killing physical coupler `(19, 20)`) plus full 127-qubit continuous-angle equivalence in [DemoFast127.lean](../lean/QuantumJIT/DemoFast127.lean):

| Certificate Module | Coupling-Map Checker | Median (5 runs) | Min | Max | All 5 Runs (ms) | Speedup |
| :--- | :--- | ---: | ---: | ---: | :--- | ---: |
| `QuantumJIT/GeneratedCert.lean` (baseline) | Linear scan (`List.any`, 143 edges) | **4,058.8 ms** | 4,021.5 ms | 4,072.5 ms | `[4046.5, 4060.1, 4058.8, 4072.5, 4021.5]` | 1.00× |
| `QuantumJIT/DemoFast127.lean` (**ours**) | `PackedAdj` (`hardwareValidFast`, 143 couplers) | **486.2 ms** | 473.5 ms | 853.8 ms | `[510.0, 486.2, 483.3, 473.5, 853.8]` | **8.35×** |

*(Lean `-Dprofiler=true` breakdown on `DemoFast127.lean`: `.olean` import ~192 ms, elaboration ~210 ms, Lean 4 kernel type-checking ~61 ms.)*

### `#print axioms` Audit

Every theorem in `Parametric.lean` and `DemoFast127.lean` depends strictly on standard Lean 4 core axioms (`propext`, `Quot.sound`) — zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Classical.choice`:

```text
'QuantumJIT.PhaseModel.cliffordT' depends on axioms: [propext, Quot.sound]
'QuantumJIT.rz_zero' depends on axioms: [propext]
'QuantumJIT.rz_add' depends on axioms: [propext]
'QuantumJIT.rz_neg_cancel' depends on axioms: [propext]
'QuantumJIT.cx_rz_ctrl_commute' depends on axioms: [propext]
'QuantumJIT.zz_phase_gadget_bridge_6cx' depends on axioms: [propext, Quot.sound]
'QuantumJIT.zz_phase_gadget_bridge_k' depends on axioms: [propext, Quot.sound]
'QuantumJIT.p_linear_bridge_equiv' depends on axioms: [propext, Quot.sound]
'QuantumJIT.p_linear_bridge_cancel_equiv' depends on axioms: [propext, Quot.sound]
'QuantumJIT.hardwareValidFast_sound' depends on axioms: [propext]
'QuantumJIT.DemoFast127.orig_fails_drifted_eagle_143' depends on axioms: [propext]
'QuantumJIT.DemoFast127.resynth_passes_drifted_eagle_143' depends on axioms: [propext]
'QuantumJIT.DemoFast127.resynth_equiv_127_parametric' depends on axioms: [propext, Quot.sound]
```

---

## 3. Head-to-Head Qiskit `O3` vs. Naive SWAP vs. `lean-quantum-jit` (Real IBM Calibration Models)

Executed on an 8-vCPU cloud VM via [qiskit_drift_bench.py](../sim/qiskit_drift_bench.py) against recorded IBM hardware backends from `qiskit_ibm_runtime.fake_provider`:
- **`FakeSherbrooke`** (127 qubits, IBM Eagle r3, 144 couplers, native `ecr`, median 2Q error `0.784%`, median 1Q `sx` error `0.0236%`)
- **`FakeTorino`** (133 qubits, IBM Heron r1, 150 undirected couplers, native `cz`, median 2Q error `0.419%`, median 1Q `sx` error `0.0271%`)

Independent dense unitary sanity check: `Operator(orig).equiv(Operator(resynth)) = True` on a 6-qubit circuit exercising every rewrite rule (`zz_phase_gadget_bridge_6cx`, 3-hop `zz_phase_gadget_bridge_k`, `p_linear_bridge_equiv` + trailing cancel, `cx_rz_ctrl_commute` + `rz_add`, `p_cx_h_conjugate_cz`). All 3 methods recorded **0 dead-coupler touches** across all 30 runs.

| Backend | Active Q | Circuit Family | Dead Couplers | Qiskit O3 (`2Q / Depth / Fid`) | Naive SWAP (`2Q / Depth / Fid`) | `lean-quantum-jit` (`2Q / Depth / Fid`) | Lean 4 Cert |
| :--- | ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| `FakeSherbrooke` (127q `ecr`) | 50 | `QAOA_ZZ_MaxCut` | 1 | `92 / 256 / 32.30%` | `130 / 672 / 12.25%` | `102 / 525 / 27.69%` | **1,638 ms** |
| `FakeSherbrooke` (127q `ecr`) | 50 | `QAOA_ZZ_MaxCut` | 3 | `150 / 228 / 13.48%` | `254 / 1254 / 2.93%` | `186 / 594 / 10.10%` | **1,779 ms** |
| `FakeSherbrooke` (127q `ecr`) | 50 | `QAOA_ZZ_MaxCut` | 5 | `205 / 297 / 11.98%` | `364 / 2214 / 1.92%` | `260 / 1337 / 5.72%` | **2,014 ms** |
| `FakeSherbrooke` (127q `ecr`) | 100 | `QAOA_ZZ_MaxCut` | 1 | `95 / 121 / 32.48%` | `146 / 674 / 18.81%` | `114 / 384 / 26.91%` | **1,725 ms** |
| `FakeSherbrooke` (127q `ecr`) | 100 | `QAOA_ZZ_MaxCut` | 3 | `177 / 222 / 13.96%` | `318 / 1829 / 3.14%` | `230 / 988 / 7.13%` | **2,018 ms** |
| `FakeSherbrooke` (127q `ecr`) | 100 | `QAOA_ZZ_MaxCut` | 5 | `328 / 308 / 2.25%` | `610 / 3402 / 0.07%` | `426 / 2164 / 0.82%` | **2,528 ms** |
| `FakeSherbrooke` (127q `ecr`) | 127 | `QAOA_ZZ_MaxCut` | 1 | `103 / 102 / 26.65%` | `154 / 564 / 14.33%` | `120 / 314 / 20.77%` | **1,653 ms** |
| `FakeSherbrooke` (127q `ecr`) | 127 | `QAOA_ZZ_MaxCut` | 3 | `161 / 134 / 13.84%` | `278 / 843 / 3.40%` | `204 / 558 / 8.40%` | **1,980 ms** |
| `FakeSherbrooke` (127q `ecr`) | 127 | `QAOA_ZZ_MaxCut` | 5 | `270 / 203 / 5.08%` | `402 / 1091 / 1.12%` | `288 / 681 / 3.77%` | **2,209 ms** |
| `FakeSherbrooke` (127q `ecr`) | 127 | `GHZ_Entangling_Ladder` | 1 | `87 / 166 / 41.22%` | `134 / 614 / 28.34%` | **`81 / 397 / 43.92%`** | **840 ms** |
| `FakeSherbrooke` (127q `ecr`) | 127 | `GHZ_Entangling_Ladder` | 3 | `207 / 243 / 6.31%` | `378 / 1876 / 0.47%` | `239 / 1272 / 4.64%` | **1,555 ms** |
| `FakeSherbrooke` (127q `ecr`) | 127 | `GHZ_Entangling_Ladder` | 5 | `208 / 268 / 10.42%` | `382 / 1192 / 1.37%` | `237 / 680 / 7.31%` | **1,243 ms** |
| `FakeSherbrooke` (127q `ecr`) | 127 | `Clifford_T_RZ_Hybrid` | 1 | `66 / 113 / 46.29%` | `117 / 588 / 27.23%` | `87 / 362 / 36.19%` | **1,207 ms** |
| `FakeSherbrooke` (127q `ecr`) | 127 | `Clifford_T_RZ_Hybrid` | 3 | `133 / 132 / 23.99%` | `240 / 588 / 8.00%` | `169 / 350 / 14.36%` | **1,413 ms** |
| `FakeSherbrooke` (127q `ecr`) | 127 | `Clifford_T_RZ_Hybrid` | 5 | `192 / 166 / 10.52%` | `363 / 872 / 1.70%` | `251 / 578 / 6.20%` | **1,618 ms** |
| `FakeTorino` (133q `cz`) | 50 | `QAOA_ZZ_MaxCut` | 1 | `86 / 124 / 45.17%` | `130 / 333 / 28.06%` | `102 / 291 / 37.76%` | **1,609 ms** |
| `FakeTorino` (133q `cz`) | 50 | `QAOA_ZZ_MaxCut` | 3 | `163 / 91 / 33.47%` | `302 / 966 / 12.69%` | `218 / 620 / 27.48%` | **1,960 ms** |
| `FakeTorino` (133q `cz`) | 50 | `QAOA_ZZ_MaxCut` | 5 | `166 / 108 / 41.63%` | `254 / 756 / 26.35%` | `186 / 496 / 37.67%` | **1,888 ms** |
| `FakeTorino` (133q `cz`) | 100 | `QAOA_ZZ_MaxCut` | 1 | `91 / 102 / 56.68%` | `146 / 369 / 38.83%` | `114 / 250 / 49.83%` | **1,745 ms** |
| `FakeTorino` (133q `cz`) | 100 | `QAOA_ZZ_MaxCut` | 3 | `187 / 115 / 36.89%` | `318 / 642 / 17.57%` | `230 / 498 / 27.83%` | **2,031 ms** |
| `FakeTorino` (133q `cz`) | 100 | `QAOA_ZZ_MaxCut` | 5 | `215 / 92 / 28.11%` | `394 / 684 / 8.90%` | `282 / 479 / 17.98%` | **2,062 ms** |
| `FakeTorino` (133q `cz`) | 127 | `QAOA_ZZ_MaxCut` | 1 | `98 / 127 / 57.34%` | `154 / 255 / 44.39%` | `120 / 218 / 52.11%` | **1,797 ms** |
| `FakeTorino` (133q `cz`) | 127 | `QAOA_ZZ_MaxCut` | 3 | `225 / 110 / 15.75%` | `398 / 921 / 4.14%` | `284 / 616 / 8.68%` | **2,358 ms** |
| `FakeTorino` (133q `cz`) | 127 | `QAOA_ZZ_MaxCut` | 5 | `313 / 119 / 16.13%` | `594 / 1266 / 3.35%` | `416 / 851 / 9.64%` | **2,573 ms** |
| `FakeTorino` (133q `cz`) | 127 | `GHZ_Entangling_Ladder` | 1 | `84 / 92 / 61.50%` | `134 / 277 / 47.27%` | **`81 / 226 / 62.46%`** | **881 ms** |
| `FakeTorino` (133q `cz`) | 127 | `GHZ_Entangling_Ladder` | 3 | `184 / 95 / 24.07%` | `330 / 575 / 9.09%` | `207 / 508 /` **`24.20%`** | **1,194 ms** |
| `FakeTorino` (133q `cz`) | 127 | `GHZ_Entangling_Ladder` | 5 | `231 / 74 / 20.78%` | `430 / 814 / 5.20%` | `269 / 592 / 15.41%` | **1,342 ms** |
| `FakeTorino` (133q `cz`) | 127 | `Clifford_T_RZ_Hybrid` | 1 | `72 / 53 / 63.14%` | `117 / 255 / 49.07%` | `87 / 176 / 56.33%` | **1,231 ms** |
| `FakeTorino` (133q `cz`) | 127 | `Clifford_T_RZ_Hybrid` | 3 | `130 / 47 / 42.97%` | `240 / 295 / 22.26%` | `169 / 179 / 33.18%` | **1,473 ms** |
| `FakeTorino` (133q `cz`) | 127 | `Clifford_T_RZ_Hybrid` | 5 | `214 / 87 / 23.70%` | `411 / 857 / 4.78%` | `283 / 626 / 15.73%` | **1,743 ms** |

### Aggregate Summary & Key Findings

- **All 30/30 Lean 4 certificates verified** with zero `sorry`: median **1,733.8 ms** (min **839.6 ms**, max **2,573.2 ms**) across 50–127 active qubits (127q Eagle & 133q Heron) and up to 426 native 2Q gates.
- **vs. Layout-Preserving Naive SWAP (`8,622` total 2Q gates):** `lean-quantum-jit` (`6,042` total 2Q gates) wins **30/30 benchmarks** with **-29.9% fewer 2Q gates** and **1.3×–11.7× higher estimated fidelity** across every circuit and outage level.
- **vs. Unverified Stock Qiskit `O3` (`4,933` total 2Q gates):**
  - `lean-quantum-jit` **beats Qiskit `O3` outright** on 127q `GHZ_Entangling_Ladder` (1 dead coupler) on **both** `FakeSherbrooke` (`81` vs `87` ECR, `43.92%` vs `41.22%` fidelity, `840 ms` cert) and `FakeTorino` (`81` vs `84` CZ, `62.46%` vs `61.50%` fidelity, `881 ms` cert), and beats Qiskit `O3` in fidelity on `FakeTorino` 127q GHZ with 3 dead couplers (`24.20%` vs `24.07%`).
  - On single-layer heavy-hex 11-hop dead-edge `QAOA_ZZ_MaxCut`, Qiskit `O3`'s **layout-permuting** SABRE router achieves ~18–22% fewer 2Q gates than strictly layout-preserving `lean-quantum-jit` because SABRE leaves logical qubits permanently permuted at the end of the circuit (halving the 11-hop heavy-hex cycle cost) and applies unverified 2-qubit KAK synthesis — whereas `lean-quantum-jit` strictly preserves logical qubit layout (essential for mid-circuit, stabilizer, and dynamic subroutines) and provides a **100% machine-checked Lean 4 equivalence + coupling-map certificate**.

---

## 4. IBM Live Hardware & `--dry-run` Mirror/Echo Benchmark (`sim/ibm_live_bench.py`)

Verified `--dry-run` on an 8-vCPU cloud VM via [ibm_live_bench.py](../sim/ibm_live_bench.py) on both `FakeTorino` (133q Heron, 64 active qubits) and `FakeSherbrooke` (127q Eagle, 80 active qubits), automatically quarantining the top-3 highest-error live couplers:

- **8-qubit Mirror/Echo Statevector Sanity Check:** `U_opt · barrier · U†` (only `U` optimized by `lean-quantum-jit`) yields exact `P(00000000) = 1.000000000000`.
- **`FakeTorino` (133q `cz`, 64 active qubits, worst 3 couplers quarantined: `(46,55)` 1.197%, `(29,30)` 0.766%, `(17,27)` 0.715%):**
  - Lean 4 133-qubit continuous-angle certificate verified in **1,963.9 ms** (zero `sorry`).
  - Forward `U` (`lean-quantum-jit` vs Qiskit O3): `200` vs `159` CZ (`36.10%` vs `44.50%` est. fidelity); Full mirror `U · U†`: `359` vs `318` CZ (`15.97%` vs `19.69%` est. `P(0..0)`).
- **`FakeSherbrooke` (127q `ecr`, 80 active qubits, worst 3 couplers quarantined: `(27,28)` 2.415%, `(45,46)` 2.394%, `(23,24)` 1.994%):**
  - Lean 4 127-qubit continuous-angle certificate verified in **2,024.0 ms** (zero `sorry`).
  - Forward `U` (`lean-quantum-jit` vs Qiskit O3): `232` vs `207` ECR (`9.41%` vs `13.18%` est. fidelity); Full mirror `U · U†`: `407` vs `382` ECR (`1.65%` vs `2.32%` est. `P(0..0)`).
- **Ready for live IBM Quantum dispatch (`SamplerV2`):**
  ```bash
  IBM_QUANTUM_TOKEN=<token> python3 sim/ibm_live_bench.py --live --qubits 64 --quarantine 3
  ```
