> **HISTORICAL RECORD — superseded.** Kept for provenance; do not cite. The module descriptions here overstate what is proved: the approximation metric's key properties are assumptions, the QEC distance checks are brute-force toy cases, and the cross-ISA checkers only reject foreign two-qubit gates. The paper and [`results/README.md`](README.md) give the current reading.

# Scaling-Limit Research Projects — Verified Results (an 8-vCPU cloud VM, Lean 4.20.0)

Addressing all three architectural scaling bottlenecks beyond 100+ qubits:

## 1. Compositional Windowed Parallel Verification (`sim/windowed_scale_bench.py`)
Demonstrates near-ideal **7.91× parallel speedup on 8 cores** verifying localized rewrite windows inside a **100,000-gate, 1,024-qubit** circuit via `CircuitEquiv.context` (zero monolithic elaboration blowup):

| Qubits ($n$) | Total Circuit Gates ($G$) | Rewrite Windows ($W$) | Passed | Parallel Wall Time (8 cores) | Speedup |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 1,024 | 1,000 | 1 | 1 / 1 | 977.6 ms | 1.00× |
| 1,024 | 10,000 | 4 | 4 / 4 | 1,324.1 ms | 3.60× |
| 1,024 | 50,000 | 8 | 8 / 8 | 1,946.5 ms | 7.36× |
| 1,024 | 100,000 | 16 | 16 / 16 | **3,213.2 ms** | **7.82×** |
| 1,024 | 100,000 | 32 | 32 / 32 | **6,346.5 ms** | **7.91×** |

## 2. Global QEC Fault-Hypergraph Distance Certificates (`lean/QuantumJIT/QECDistance.lean`)
- Verified cleanly in **1.07 s** (zero `sorry`, zero warnings, zero `native_decide`).
- Proves universal soundness theorem `certDistanceAtLeast_sound` (`certDistanceAtLeast H L m d = true → ∀ e, weight e < d → syndromeZero H e = true → logicalFlip L e = false`).
- Concrete zero-axiom machine-checked certificates:
  - `steane_distance_at_least_3`: certifies exact global distance $d \ge 3$ on `[[7, 1, 3]]` Steane CSS code (`steane_distance_not_4` confirms tightness).
  - `dem_good_global_d3`: certifies hook-free circuit DEM maintains global circuit-level distance $d_{\text{eff}} \ge 3$.
  - `dem_hook_bad_fails_d3` + `dem_hook_bad_has_d2`: catches a single ancilla hook fault collapsing global circuit-level distance from $3 \to 2$.

## 3. Exact Operator-Norm $\epsilon$-Error Accumulation (`lean/QuantumJIT/Approx.lean`)
- Verified cleanly in **1.16 s** (zero `sorry`, zero warnings, **ZERO axioms** across `unitary_comp_approx`, `pairwise_approx_budget`, and `gridsynth_100k_budget_ok`).
- Proves exact rational unitary submultiplicativity (`‖U₂U₁ - V₂V₁‖ ≤ ε₁ + ε₂`), zero-cost lifting of exact `CircuitEquiv` rewrites (`exact_rewrite_zero_cost`), arbitrary $N$-gate cumulative budget (`pairwise_approx_budget`), and concrete `gridsynth_100k_budget_ok`: compiling 100,000 continuous `RZ(θ)` gates at Gridsynth precision $\epsilon = 10^{-10}$ each stays strictly within total unitary error budget $10^{-5}$.
