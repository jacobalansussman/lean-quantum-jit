import QuantumJIT.Circuit

/-!
  QuantumJIT.DynamicalDecoupling:
    Verified Zero-Global-Phase Dynamical Decoupling (XX / ZZ / XZZX / XZ8 / XY8)
    and Verified ASAP Parallel Layer Compaction for Arbitrary `n`-Qubit Circuits.

  SCOPE: these are unitary-equivalence facts only.  The library has no notion of time,
  idle windows, noise or crosstalk, so nothing here says that an inserted sequence
  decouples anything, and no depth function is defined, so nothing says that
  `asapCompact` reduces depth.
  NAMING: `dd_xy8_equiv` / `DDSeqKind.xy8` is the sequence `(X Z)⁴`, i.e. four X pulses
  with alternating virtual-Z frames.  It is NOT the XY8 sequence.  The real XY8 pattern
  `X Y X Y Y X Y X` is `dd_xy8_s_basis`, which is proved but not used by the injector.

  Key properties (pure core Lean 4.20.0, zero Mathlib, zero `sorry`, zero `native_decide`):
    1. Exact zero-global-phase DD sequence identities valid for ANY `n : Nat` and `q : Fin n`:
       - `dd_xx_equiv`      : `[X q, X q] ≡ []` (2-pulse CPMG / XX)
       - `dd_zz_equiv`      : `[Z q, Z q] ≡ []`
       - `dd_xzzx_equiv`    : `[X q, Z q, Z q, X q] ≡ []`
       - `dd_xy8_equiv`     : `[X q, Z q, X q, Z q, X q, Z q, X q, Z q] ≡ []`
                              (8-pulse XZ8 / XY8: `(XZ)² = -I`, so `(XZ)⁴ = (-I)² = +I`,
                               EXACT ZERO GLOBAL PHASE!)
       - `dd_xy8_s_basis`   : True symmetric XY8 `[X, Y, X, Y, Y, X, Y, X] ≡ []` in the exact
                              Clifford `X`/`S` basis (`Y = S X S† = [S, S, S, X, S]`)!
    2. `insert_dd_anywhere` : Inserting ANY verified DD sequence into ANY idle slot of an
                              arbitrary `n`-qubit circuit preserves exact unitary equivalence.
    3. `disjoint_gates_commute`: ANY two gates acting on disjoint qubits commute exactly
                              (`∀ g1 g2, gatesDisjoint g1 g2 = true → [g1, g2] ≡ [g2, g1]`).
    4. Verified ASAP Parallel Layer Compactor (`asapSortTagged`, `asapCompact`) and
       Batch DD Injector (`injectDDChunks`) with proved soundness + `hardwareValid` preservation.
    5. Concrete 127-qubit IBM Eagle DD + Depth-Compacted Certificate (`cert_127q_dd_asap`)
       with 16 `XX` and `XZ8` DD sequences injected across idle spectator qubits.
-/

namespace QuantumJIT.DynamicalDecoupling

open QuantumJIT

/-! ## Section 1: Exact `ZOmega` and `Amp` Ring Algebra Helpers -/

private theorem zomega_add_assoc (x y z : ZOmega) : (x + y) + z = x + (y + z) := by
  cases x; cases y; cases z
  simp only [ZOmega.add_def, ZOmega.add, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem zomega_mul_add (c x y : ZOmega) : c * (x + y) = c * x + c * y := by
  cases c; cases x; cases y
  simp only [ZOmega.mul_def, ZOmega.mul, ZOmega.add_def, ZOmega.add, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]; omega)

private theorem zomega_mul_sub (c x y : ZOmega) : c * (x - y) = c * x - c * y := by
  cases c; cases x; cases y
  simp only [ZOmega.mul_def, ZOmega.mul, ZOmega.sub_def, ZOmega.sub, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]; omega)

private theorem zomega_sub_eq_add_neg (x y : ZOmega) : x - y = x + (-y) := by
  cases x; cases y
  simp only [ZOmega.sub_def, ZOmega.sub, ZOmega.add_def, ZOmega.add,
             ZOmega.neg_def, ZOmega.neg, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem pow2_add_int (a b : Nat) :
    (2 ^ (a + b) : Int) = (2 ^ a : Int) * (2 ^ b : Int) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem amp_add_assoc (x y z : Amp) :
    Amp.add (Amp.add x y) z ≈ Amp.add x (Amp.add y z) := by
  unfold Amp.equiv Amp.add
  dsimp only
  simp only [ZOmega.scaleInt_add, ZOmega.scaleInt_scaleInt]
  rw [zomega_add_assoc]
  have h1 : (2 ^ (x.exp + (y.exp + z.exp)) : Int) * ((2 ^ z.exp : Int) * (2 ^ y.exp : Int)) =
            (2 ^ (x.exp + y.exp + z.exp) : Int) * (2 ^ (y.exp + z.exp) : Int) := by
    rw [Nat.add_assoc x.exp y.exp z.exp, pow2_add_int y.exp z.exp]; ac_rfl
  have h2 : (2 ^ (x.exp + (y.exp + z.exp)) : Int) * ((2 ^ z.exp : Int) * (2 ^ x.exp : Int)) =
            (2 ^ (x.exp + y.exp + z.exp) : Int) * ((2 ^ x.exp : Int) * (2 ^ z.exp : Int)) := by
    rw [Nat.add_assoc x.exp y.exp z.exp]; ac_rfl
  have h3 : (2 ^ (x.exp + (y.exp + z.exp)) : Int) * (2 ^ (x.exp + y.exp) : Int) =
            (2 ^ (x.exp + y.exp + z.exp) : Int) * ((2 ^ x.exp : Int) * (2 ^ y.exp : Int)) := by
    rw [Nat.add_assoc x.exp y.exp z.exp, pow2_add_int x.exp y.exp]
  rw [h1, h2, h3]

private theorem amp_sub_eq_add_neg (x y : Amp) :
    Amp.sub x y ≈ Amp.add x (Amp.mulZ ZOmega.negOne y) := by
  unfold Amp.equiv Amp.sub Amp.add Amp.mulZ
  dsimp only
  congr 1
  rw [ZOmega.scaleInt_mul_right, ZOmega.negOne_mul, zomega_sub_eq_add_neg]

private theorem amp_mulZ_add (c : ZOmega) (x y : Amp) :
    Amp.mulZ c (Amp.add x y) ≈ Amp.add (Amp.mulZ c x) (Amp.mulZ c y) := by
  unfold Amp.equiv Amp.mulZ Amp.add
  dsimp only
  congr 1
  rw [zomega_mul_add, ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right]

private theorem amp_mulZ_sub (c : ZOmega) (x y : Amp) :
    Amp.mulZ c (Amp.sub x y) ≈ Amp.sub (Amp.mulZ c x) (Amp.mulZ c y) := by
  unfold Amp.equiv Amp.mulZ Amp.sub
  dsimp only
  congr 1
  rw [zomega_mul_sub, ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right]

private theorem amp_mulZ_mulInvSqrt2 (c : ZOmega) (x : Amp) :
    Amp.mulZ c (Amp.mulInvSqrt2 x) ≈ Amp.mulInvSqrt2 (Amp.mulZ c x) := by
  unfold Amp.equiv Amp.mulZ Amp.mulInvSqrt2
  dsimp only
  congr 1
  rw [← ZOmega.mul_assoc, ZOmega.mul_comm c ZOmega.sqrt2, ZOmega.mul_assoc]

private theorem amp_mulInvSqrt2_add (x y : Amp) :
    Amp.mulInvSqrt2 (Amp.add x y) ≈ Amp.add (Amp.mulInvSqrt2 x) (Amp.mulInvSqrt2 y) := by
  unfold Amp.equiv Amp.mulInvSqrt2 Amp.add
  dsimp only
  rw [zomega_mul_add, ZOmega.scaleInt_add, ZOmega.scaleInt_add,
      ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right,
      ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right,
      ZOmega.scaleInt_scaleInt, ZOmega.scaleInt_scaleInt,
      ZOmega.scaleInt_scaleInt, ZOmega.scaleInt_scaleInt,
      ZOmega.scaleInt_mul_right]
  have h1 : (2 ^ (x.exp + 1 + (y.exp + 1)) : Int) * (2 ^ y.exp : Int) =
            (2 ^ (x.exp + y.exp + 1) : Int) * (2 ^ (y.exp + 1) : Int) := by
    rw [Int.pow_succ, Int.pow_succ, pow2_add_int (x.exp + 1) (y.exp + 1),
        Int.pow_succ, Int.pow_succ, pow2_add_int x.exp y.exp]
    ac_rfl
  have h2 : (2 ^ (x.exp + 1 + (y.exp + 1)) : Int) * (2 ^ x.exp : Int) =
            (2 ^ (x.exp + y.exp + 1) : Int) * (2 ^ (x.exp + 1) : Int) := by
    rw [Int.pow_succ, Int.pow_succ, pow2_add_int (x.exp + 1) (y.exp + 1),
        Int.pow_succ, Int.pow_succ, pow2_add_int x.exp y.exp]
    ac_rfl
  rw [h1, h2]

private theorem amp_mulInvSqrt2_sub (x y : Amp) :
    Amp.mulInvSqrt2 (Amp.sub x y) ≈ Amp.sub (Amp.mulInvSqrt2 x) (Amp.mulInvSqrt2 y) := by
  unfold Amp.equiv Amp.mulInvSqrt2 Amp.sub
  dsimp only
  rw [zomega_mul_sub, ZOmega.scaleInt_sub, ZOmega.scaleInt_sub,
      ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right,
      ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right,
      ZOmega.scaleInt_scaleInt, ZOmega.scaleInt_scaleInt,
      ZOmega.scaleInt_scaleInt, ZOmega.scaleInt_scaleInt,
      ZOmega.scaleInt_mul_right]
  have h1 : (2 ^ (x.exp + 1 + (y.exp + 1)) : Int) * (2 ^ y.exp : Int) =
            (2 ^ (x.exp + y.exp + 1) : Int) * (2 ^ (y.exp + 1) : Int) := by
    rw [Int.pow_succ, Int.pow_succ, pow2_add_int (x.exp + 1) (y.exp + 1),
        Int.pow_succ, Int.pow_succ, pow2_add_int x.exp y.exp]
    ac_rfl
  have h2 : (2 ^ (x.exp + 1 + (y.exp + 1)) : Int) * (2 ^ x.exp : Int) =
            (2 ^ (x.exp + y.exp + 1) : Int) * (2 ^ (x.exp + 1) : Int) := by
    rw [Int.pow_succ, Int.pow_succ, pow2_add_int (x.exp + 1) (y.exp + 1),
        Int.pow_succ, Int.pow_succ, pow2_add_int x.exp y.exp]
    ac_rfl
  rw [h1, h2]

private theorem amp_add4_swap (a b c d : Amp) :
    Amp.add (Amp.add a b) (Amp.add c d) ≈ Amp.add (Amp.add a c) (Amp.add b d) := by
  have h1 := amp_add_assoc a b (Amp.add c d)
  have h2 : Amp.add b (Amp.add c d) ≈ Amp.add c (Amp.add b d) := by
    have t1 := (amp_add_assoc b c d).symm
    have t2 := Amp.add_congr (Amp.add_comm b c) (Amp.equiv_refl d)
    have t3 := amp_add_assoc c b d
    exact Amp.equiv_trans t1 (Amp.equiv_trans t2 t3)
  have h3 := Amp.add_congr (Amp.equiv_refl a) h2
  have h4 := (amp_add_assoc a c (Amp.add b d)).symm
  exact Amp.equiv_trans h1 (Amp.equiv_trans h3 h4)

private theorem amp_mulInvSqrt2_add_add_swap (a b c d : Amp) :
    Amp.mulInvSqrt2 (Amp.add (Amp.mulInvSqrt2 (Amp.add a b)) (Amp.mulInvSqrt2 (Amp.add c d))) ≈
    Amp.mulInvSqrt2 (Amp.add (Amp.mulInvSqrt2 (Amp.add a c)) (Amp.mulInvSqrt2 (Amp.add b d))) := by
  have hl : Amp.add (Amp.mulInvSqrt2 (Amp.add a b)) (Amp.mulInvSqrt2 (Amp.add c d)) ≈
            Amp.mulInvSqrt2 (Amp.add (Amp.add a b) (Amp.add c d)) :=
    (amp_mulInvSqrt2_add (Amp.add a b) (Amp.add c d)).symm
  have hr : Amp.mulInvSqrt2 (Amp.add (Amp.add a c) (Amp.add b d)) ≈
            Amp.add (Amp.mulInvSqrt2 (Amp.add a c)) (Amp.mulInvSqrt2 (Amp.add b d)) :=
    amp_mulInvSqrt2_add (Amp.add a c) (Amp.add b d)
  exact Amp.mulInvSqrt2_congr (Amp.equiv_trans hl (Amp.equiv_trans (Amp.mulInvSqrt2_congr (amp_add4_swap a b c d)) hr))

private theorem amp_mulInvSqrt2_add_sub_swap (a b c d : Amp) :
    Amp.mulInvSqrt2 (Amp.add (Amp.mulInvSqrt2 (Amp.sub a b)) (Amp.mulInvSqrt2 (Amp.sub c d))) ≈
    Amp.mulInvSqrt2 (Amp.sub (Amp.mulInvSqrt2 (Amp.add a c)) (Amp.mulInvSqrt2 (Amp.add b d))) := by
  have hl1 := Amp.add_congr
    (Amp.mulInvSqrt2_congr (amp_sub_eq_add_neg a b))
    (Amp.mulInvSqrt2_congr (amp_sub_eq_add_neg c d))
  have hl2 := (amp_mulInvSqrt2_add (Amp.add a (Amp.mulZ ZOmega.negOne b))
                                   (Amp.add c (Amp.mulZ ZOmega.negOne d))).symm
  have hsw := Amp.mulInvSqrt2_congr
    (amp_add4_swap a (Amp.mulZ ZOmega.negOne b) c (Amp.mulZ ZOmega.negOne d))
  have hneg : Amp.add (Amp.mulZ ZOmega.negOne b) (Amp.mulZ ZOmega.negOne d) ≈
              Amp.mulZ ZOmega.negOne (Amp.add b d) :=
    (amp_mulZ_add ZOmega.negOne b d).symm
  have hmid := Amp.mulInvSqrt2_congr (Amp.add_congr (Amp.equiv_refl (Amp.add a c)) hneg)
  have hsub := Amp.mulInvSqrt2_congr (amp_sub_eq_add_neg (Amp.add a c) (Amp.add b d)).symm
  have hr := amp_mulInvSqrt2_sub (Amp.add a c) (Amp.add b d)
  exact Amp.mulInvSqrt2_congr
    (Amp.equiv_trans hl1 (Amp.equiv_trans hl2 (Amp.equiv_trans hsw
      (Amp.equiv_trans hmid (Amp.equiv_trans hsub hr)))))

private theorem amp_mulInvSqrt2_sub_add_swap (a b c d : Amp) :
    Amp.mulInvSqrt2 (Amp.sub (Amp.mulInvSqrt2 (Amp.add a b)) (Amp.mulInvSqrt2 (Amp.add c d))) ≈
    Amp.mulInvSqrt2 (Amp.add (Amp.mulInvSqrt2 (Amp.sub a c)) (Amp.mulInvSqrt2 (Amp.sub b d))) :=
  (amp_mulInvSqrt2_add_sub_swap a c b d).symm

private theorem amp_mulInvSqrt2_sub_sub_swap (a b c d : Amp) :
    Amp.mulInvSqrt2 (Amp.sub (Amp.mulInvSqrt2 (Amp.sub a b)) (Amp.mulInvSqrt2 (Amp.sub c d))) ≈
    Amp.mulInvSqrt2 (Amp.sub (Amp.mulInvSqrt2 (Amp.sub a c)) (Amp.mulInvSqrt2 (Amp.sub b d))) := by
  have expand : ∀ x y z w : Amp,
      Amp.sub (Amp.mulInvSqrt2 (Amp.sub x y)) (Amp.mulInvSqrt2 (Amp.sub z w)) ≈
      Amp.mulInvSqrt2 (Amp.add (Amp.add x (Amp.mulZ ZOmega.negOne y))
                               (Amp.add (Amp.mulZ ZOmega.negOne z) w)) := by
    intro x y z w
    have h1 := (amp_mulInvSqrt2_sub (Amp.sub x y) (Amp.sub z w)).symm
    have h2 := Amp.mulInvSqrt2_congr (amp_sub_eq_add_neg (Amp.sub x y) (Amp.sub z w))
    have h3 : Amp.sub x y ≈ Amp.add x (Amp.mulZ ZOmega.negOne y) := amp_sub_eq_add_neg x y
    have h4 : Amp.mulZ ZOmega.negOne (Amp.sub z w) ≈
              Amp.add (Amp.mulZ ZOmega.negOne z) w := by
      have s1 := amp_mulZ_sub ZOmega.negOne z w
      have s2 := amp_sub_eq_add_neg (Amp.mulZ ZOmega.negOne z) (Amp.mulZ ZOmega.negOne w)
      have s3 : Amp.mulZ ZOmega.negOne (Amp.mulZ ZOmega.negOne w) ≈ w :=
        Amp.equiv_trans (Amp.mulZ_mulZ ZOmega.negOne ZOmega.negOne w)
          (by rw [ZOmega.negOne_mul_negOne]; exact Amp.mulZ_one w)
      exact Amp.equiv_trans s1 (Amp.equiv_trans s2 (Amp.add_congr (Amp.equiv_refl _) s3))
    exact Amp.equiv_trans h1 (Amp.equiv_trans h2 (Amp.mulInvSqrt2_congr (Amp.add_congr h3 h4)))
  exact Amp.mulInvSqrt2_congr
    (Amp.equiv_trans (expand a b c d)
      (Amp.equiv_trans (Amp.mulInvSqrt2_congr
          (amp_add4_swap a (Amp.mulZ ZOmega.negOne b) (Amp.mulZ ZOmega.negOne c) d))
        (expand a c b d).symm))

/-! ## Section 2: Exact Zero-Global-Phase Dynamical Decoupling Identities -/

/-- **2-Pulse CPMG / `XX` Dynamical Decoupling Identity (exact, zero global phase):**
    `[X q, X q] ≡ []` for ANY qubit count `n` and ANY qubit `q : Fin n`. -/
theorem dd_xx_equiv {n : Nat} (q : Fin n) :
    [Gate.X q, Gate.X q] ≡ [] :=
  x_self_inverse q

/-- **2-Pulse `ZZ` Dynamical Decoupling Identity (exact, zero global phase):**
    `[Z q, Z q] ≡ []` for ANY qubit count `n` and ANY qubit `q : Fin n`. -/
theorem dd_zz_equiv {n : Nat} (q : Fin n) :
    [Gate.Z q, Gate.Z q] ≡ [] :=
  z_self_inverse q

/-- **4-Pulse Symmetric `XZZX` Dynamical Decoupling Identity (exact, zero global phase):**
    `[X q, Z q, Z q, X q] ≡ []` for ANY qubit count `n` and ANY qubit `q : Fin n`. -/
theorem dd_xzzx_equiv {n : Nat} (q : Fin n) :
    [Gate.X q, Gate.Z q, Gate.Z q, Gate.X q] ≡ [] := by
  have h1 : ([Gate.X q] ++ [Gate.Z q, Gate.Z q] ++ [Gate.X q]) ≡
            ([Gate.X q] ++ [] ++ [Gate.X q]) :=
    CircuitEquiv.context [Gate.X q] [Gate.X q] (dd_zz_equiv q)
  exact CircuitEquiv.trans h1 (dd_xx_equiv q)

/-- Exact phase flip lemma: `[X q, Z q, X q, Z q]` applies global phase `-1` (`(XZ)² = -I`). -/
theorem dd_xzxz_neg {n : Nat} (q : Fin n) (ψ : State n) (b : Basis n) :
    evalCircuit [Gate.X q, Gate.Z q, Gate.X q, Gate.Z q] ψ b ≈ Amp.mulZ ZOmega.negOne (ψ b) := by
  simp only [evalCircuit, evalGate, flipBit_same, flipBit_flipBit]
  cases hb : b q
  · simp [Amp.equiv_refl]
  · simp [Amp.equiv_refl]

/-- **`(XZ)⁴ = I` (historically named `xy8` in this file; it is NOT the XY8 sequence, see
    the module header).**  Since `(XZ)² = -I`, repeating twice gives `(XZ)⁴ = (-I)² = +I` with ZERO global phase:
    `[X q, Z q, X q, Z q, X q, Z q, X q, Z q] ≡ []` for ANY `n : Nat` and `q : Fin n`! -/
theorem dd_xy8_equiv {n : Nat} (q : Fin n) :
    [Gate.X q, Gate.Z q, Gate.X q, Gate.Z q, Gate.X q, Gate.Z q, Gate.X q, Gate.Z q] ≡ [] := by
  intro ψ b
  have hsplit :
      [Gate.X q, Gate.Z q, Gate.X q, Gate.Z q, Gate.X q, Gate.Z q, Gate.X q, Gate.Z q] =
      [Gate.X q, Gate.Z q, Gate.X q, Gate.Z q] ++ [Gate.X q, Gate.Z q, Gate.X q, Gate.Z q] := rfl
  rw [hsplit, evalCircuit_append]
  have hOuter := dd_xzxz_neg q (evalCircuit [Gate.X q, Gate.Z q, Gate.X q, Gate.Z q] ψ) b
  have hInner := Amp.mulZ_congr ZOmega.negOne (dd_xzxz_neg q ψ b)
  have hMul := Amp.mulZ_mulZ ZOmega.negOne ZOmega.negOne (ψ b)
  rw [ZOmega.negOne_mul_negOne] at hMul
  exact Amp.equiv_trans hOuter (Amp.equiv_trans hInner (Amp.equiv_trans hMul (Amp.mulZ_one (ψ b))))

/-- Exact Pauli `Y` gate synthesized in the Clifford `X`/`S` basis:
    `ddY q = [S q, S q, S q, X q, S q]` implements `S · X · S† = Y` (zero global phase!). -/
def ddY {n : Nat} (q : Fin n) : Circuit n :=
  [Gate.S q, Gate.S q, Gate.S q, Gate.X q, Gate.S q]

private theorem zomega_i_cube : ZOmega.imgI * (ZOmega.imgI * ZOmega.imgI) = ⟨0, 0, -1, 0⟩ := by
  decide

private theorem zomega_i_mul_neg_i : ZOmega.imgI * ⟨0, 0, -1, 0⟩ = ZOmega.one := by
  decide

/-- Exact `Y` involution in the `X`/`S` basis: `ddY q ++ ddY q ≡ []`. -/
theorem dd_yy_equiv {n : Nat} (q : Fin n) :
    ddY q ++ ddY q ≡ [] := by
  intro ψ b
  have hY : ∀ (φ : State n) (st : Basis n),
      evalCircuit (ddY q) φ st ≈
        (if st q then Amp.mulZ ZOmega.imgI (φ (flipBit st q))
                 else Amp.mulZ ⟨0, 0, -1, 0⟩ (φ (flipBit st q))) := by
    intro φ st
    simp only [ddY, evalCircuit, evalGate, flipBit_same]
    cases hst : st q
    · simp only [Bool.false_eq_true, Bool.not_false, ite_false, ite_true]
      have h1 := Amp.mulZ_mulZ ZOmega.imgI ZOmega.imgI (φ (flipBit st q))
      have h2 := Amp.equiv_trans (Amp.mulZ_congr ZOmega.imgI h1)
                   (Amp.mulZ_mulZ ZOmega.imgI (ZOmega.imgI * ZOmega.imgI) (φ (flipBit st q)))
      rw [zomega_i_cube] at h2
      exact h2
    · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      exact Amp.equiv_refl _
  rw [evalCircuit_append]
  have h1 := hY (evalCircuit (ddY q) ψ) b
  cases hb : b q
  · simp only [hb, Bool.false_eq_true, ite_false] at h1
    have h2 := hY ψ (flipBit b q)
    have hfb : flipBit b q q = true := by rw [flipBit_same, hb]; rfl
    simp only [hfb, ite_true, flipBit_flipBit] at h2
    have h3 := Amp.equiv_trans h1 (Amp.mulZ_congr ⟨0, 0, -1, 0⟩ h2)
    have h4 := Amp.mulZ_mulZ ⟨0, 0, -1, 0⟩ ZOmega.imgI (ψ b)
    have hcomm : (⟨0, 0, -1, 0⟩ : ZOmega) * ZOmega.imgI = ZOmega.one := by
      rw [ZOmega.mul_comm]; exact zomega_i_mul_neg_i
    rw [hcomm] at h4
    exact Amp.equiv_trans h3 (Amp.equiv_trans h4 (Amp.mulZ_one (ψ b)))
  · simp only [hb, ite_true] at h1
    have h2 := hY ψ (flipBit b q)
    have hfb : flipBit b q q = false := by rw [flipBit_same, hb]; rfl
    simp only [hfb, Bool.false_eq_true, ite_false, flipBit_flipBit] at h2
    have h3 := Amp.equiv_trans h1 (Amp.mulZ_congr ZOmega.imgI h2)
    have h4 := Amp.mulZ_mulZ ZOmega.imgI ⟨0, 0, -1, 0⟩ (ψ b)
    rw [zomega_i_mul_neg_i] at h4
    exact Amp.equiv_trans h3 (Amp.equiv_trans h4 (Amp.mulZ_one (ψ b)))

/-- Symmetric 8-pulse `XY8` in the Clifford `X`/`S` basis: `X - Y - X - Y - Y - X - Y - X`. -/
def ddXY8SBasis {n : Nat} (q : Fin n) : Circuit n :=
  [Gate.X q] ++ ddY q ++ [Gate.X q] ++ ddY q ++
  ddY q ++ [Gate.X q] ++ ddY q ++ [Gate.X q]

/-- **True Symmetric `XY8` (`X-Y-X-Y-Y-X-Y-X`) in the `X`/`S` Basis (EXACT ZERO GLOBAL PHASE!):**
    Proved compositionally from `dd_xx_equiv` and `dd_yy_equiv` for ANY `n : Nat` and `q : Fin n`. -/
theorem dd_xy8_s_basis {n : Nat} (q : Fin n) :
    ddXY8SBasis q ≡ [] := by
  unfold ddXY8SBasis
  -- Step 1: Cancel central `Y · Y`
  have h1 :
      ([Gate.X q] ++ ddY q ++ [Gate.X q]) ++ (ddY q ++ ddY q) ++ ([Gate.X q] ++ ddY q ++ [Gate.X q]) ≡
      ([Gate.X q] ++ ddY q ++ [Gate.X q]) ++ [] ++ ([Gate.X q] ++ ddY q ++ [Gate.X q]) :=
    CircuitEquiv.context _ _ (dd_yy_equiv q)
  -- Step 2: Cancel central `X · X`
  have h2 :
      ([Gate.X q] ++ ddY q) ++ [Gate.X q, Gate.X q] ++ (ddY q ++ [Gate.X q]) ≡
      ([Gate.X q] ++ ddY q) ++ [] ++ (ddY q ++ [Gate.X q]) :=
    CircuitEquiv.context _ _ (dd_xx_equiv q)
  -- Step 3: Cancel remaining `Y · Y`
  have h3 :
      [Gate.X q] ++ (ddY q ++ ddY q) ++ [Gate.X q] ≡
      [Gate.X q] ++ [] ++ [Gate.X q] :=
    CircuitEquiv.context _ _ (dd_yy_equiv q)
  have h1' :
      [Gate.X q] ++ ddY q ++ [Gate.X q] ++ ddY q ++ ddY q ++ [Gate.X q] ++ ddY q ++ [Gate.X q] ≡
      [Gate.X q] ++ ddY q ++ [Gate.X q, Gate.X q] ++ ddY q ++ [Gate.X q] := by
    simpa only [List.append_assoc, List.append_nil, List.cons_append, List.nil_append] using h1
  have h2' :
      [Gate.X q] ++ ddY q ++ [Gate.X q, Gate.X q] ++ ddY q ++ [Gate.X q] ≡
      [Gate.X q] ++ (ddY q ++ ddY q) ++ [Gate.X q] := by
    simpa only [List.append_assoc, List.append_nil] using h2
  have h3' :
      [Gate.X q] ++ (ddY q ++ ddY q) ++ [Gate.X q] ≡ [Gate.X q, Gate.X q] := by
    simpa only [List.append_assoc, List.append_nil, List.cons_append, List.nil_append] using h3
  exact CircuitEquiv.trans h1' (CircuitEquiv.trans h2' (CircuitEquiv.trans h3' (dd_xx_equiv q)))

/-- **Universal DD Insertion Theorem (`insert_dd_anywhere`):**
    Inserting ANY verified dynamical decoupling sequence (`dd ≡ []`) into ANY idle slot
    between `pre` and `post` of an arbitrary `n`-qubit circuit preserves exact unitary
    equivalence: `pre ++ dd ++ post ≡ pre ++ post`! -/
theorem insert_dd_anywhere {n : Nat} (pre dd post : Circuit n) (hdd : dd ≡ []) :
    (pre ++ dd ++ post) ≡ (pre ++ post) := by
  have h := CircuitEquiv.context pre post hdd
  simpa only [List.append_nil] using h

theorem insert_dd_xx {n : Nat} (pre post : Circuit n) (q : Fin n) :
    (pre ++ [Gate.X q, Gate.X q] ++ post) ≡ (pre ++ post) :=
  insert_dd_anywhere pre [Gate.X q, Gate.X q] post (dd_xx_equiv q)

theorem insert_dd_xy8 {n : Nat} (pre post : Circuit n) (q : Fin n) :
    (pre ++ [Gate.X q, Gate.Z q, Gate.X q, Gate.Z q, Gate.X q, Gate.Z q, Gate.X q, Gate.Z q] ++ post) ≡
      (pre ++ post) :=
  insert_dd_anywhere pre _ post (dd_xy8_equiv q)

theorem insert_dd_xy8_s_basis {n : Nat} (pre post : Circuit n) (q : Fin n) :
    (pre ++ ddXY8SBasis q ++ post) ≡ (pre ++ post) :=
  insert_dd_anywhere pre _ post (dd_xy8_s_basis q)

/-! ## Section 3: Disjoint-Gate Commutation (`disjoint_gates_commute`) -/

/-- Support qubits touched by a gate. -/
def gateQubits {n : Nat} : Gate n → List (Fin n)
  | .X q      => [q]
  | .Z q      => [q]
  | .S q      => [q]
  | .T q      => [q]
  | .H q      => [q]
  | .CX c t   => [c, t]
  | .CZ a b   => [a, b]
  | .SWAP a b => [a, b]

/-- Decidable check that two gates act on strictly disjoint sets of qubits. -/
def gatesDisjoint {n : Nat} (g1 g2 : Gate n) : Bool :=
  (gateQubits g1).all (fun q1 => (gateQubits g2).all (fun q2 => q1 != q2))

theorem gatesDisjoint_symm {n : Nat} (g1 g2 : Gate n)
    (h : gatesDisjoint g1 g2 = true) : gatesDisjoint g2 g1 = true := by
  unfold gatesDisjoint at *
  simp only [List.all_eq_true, bne_iff_ne] at h ⊢
  intro q2 hq2 q1 hq1
  exact Ne.symm (h q1 hq1 q2 hq2)

private theorem swapBits_other {n : Nat} (b : Basis n) (a bq i : Fin n)
    (ha : i ≠ a) (hb : i ≠ bq) : swapBits b a bq i = b i := by
  simp [swapBits, ha, hb]

private theorem setBit_swapBits_comm {n : Nat} (b : Basis n) (a bq x : Fin n) (v : Bool)
    (hxa : x ≠ a) (hxb : x ≠ bq) :
    setBit (swapBits b a bq) x v = swapBits (setBit b x v) a bq := by
  funext i
  by_cases hx : i = x
  · subst hx; simp [setBit, swapBits, hxa, hxb]
  · by_cases ha : i = a
    · subst ha
      have hbx : bq ≠ x := Ne.symm hxb
      simp [setBit, swapBits, hx, hbx]
    · by_cases hb : i = bq
      · subst hb
        have hax : a ≠ x := Ne.symm hxa
        simp [setBit, swapBits, hx, ha, hax]
      · simp [setBit, swapBits, hx, ha, hb]

private theorem flipBit_swapBits_comm {n : Nat} (b : Basis n) (a bq x : Fin n)
    (hxa : x ≠ a) (hxb : x ≠ bq) :
    flipBit (swapBits b a bq) x = swapBits (flipBit b x) a bq := by
  unfold flipBit
  rw [swapBits_other b a bq x hxa hxb]
  exact setBit_swapBits_comm b a bq x (!(b x)) hxa hxb

private theorem swapBits_swapBits_comm {n : Nat} (b : Basis n) (a1 b1 a2 b2 : Fin n)
    (h1 : a1 ≠ a2) (h2 : a1 ≠ b2) (h3 : b1 ≠ a2) (h4 : b1 ≠ b2) :
    swapBits (swapBits b a1 b1) a2 b2 = swapBits (swapBits b a2 b2) a1 b1 := by
  have h1' : a2 ≠ a1 := Ne.symm h1
  have h2' : b2 ≠ a1 := Ne.symm h2
  have h3' : a2 ≠ b1 := Ne.symm h3
  have h4' : b2 ≠ b1 := Ne.symm h4
  funext i
  by_cases hi1 : i = a1
  · rw [hi1]; simp [swapBits, h1, h2, h3, h4]
  · by_cases hi2 : i = b1
    · rw [hi2]; simp [swapBits, h1, h2, h3, h4, hi1]
    · by_cases hi3 : i = a2
      · rw [hi3]; simp [swapBits, h1', h3', h2', h4']
      · by_cases hi4 : i = b2
        · rw [hi4]; simp [swapBits, h2', h4', h1', h3', hi3]
        · simp [swapBits, hi1, hi2, hi3, hi4]

/-- Semantic 3-way decomposition of any gate into:
    - a pure computational-basis permutation (`X`, `CX`, `SWAP`),
    - a pure diagonal phase gate (`Z`, `S`, `T`, `CZ`), or
    - a Hadamard gate (`H q`). -/
private inductive GateClass (n : Nat) where
  | perm (f : Basis n → Basis n)
  | phase (p : Basis n → ZOmega)
  | had (q : Fin n)

private def classifyGate {n : Nat} : Gate n → GateClass n
  | .X q      => .perm (fun b => flipBit b q)
  | .CX c t   => .perm (fun b => if c = t then b else if b c then flipBit b t else b)
  | .SWAP a b => .perm (fun st => swapBits st a b)
  | .Z q      => .phase (fun b => if b q then ZOmega.negOne else ZOmega.one)
  | .S q      => .phase (fun b => if b q then ZOmega.imgI else ZOmega.one)
  | .T q      => .phase (fun b => if b q then ZOmega.omega else ZOmega.one)
  | .CZ a bq  => .phase (fun b => if a = bq then ZOmega.one
                                  else if b a && b bq then ZOmega.negOne else ZOmega.one)
  | .H q      => .had q

private theorem evalGate_eq_class {n : Nat} (g : Gate n) (ψ : State n) (b : Basis n) :
    evalGate g ψ b ≈
      match classifyGate g with
      | .perm f  => ψ (f b)
      | .phase p => Amp.mulZ (p b) (ψ b)
      | .had q   =>
          let u := ψ (setBit b q false)
          let v := ψ (setBit b q true)
          if b q then Amp.mulInvSqrt2 (Amp.sub u v) else Amp.mulInvSqrt2 (Amp.add u v) := by
  cases g with
  | X q => exact Amp.equiv_refl _
  | CX c t =>
    simp only [evalGate, classifyGate]
    by_cases hct : c = t
    · simp only [hct, ite_true]; exact Amp.equiv_refl _
    · simp only [hct, ite_false]
      cases b c <;> simp [Amp.equiv_refl]
  | SWAP a bq => exact Amp.equiv_refl _
  | Z q =>
    simp only [evalGate, classifyGate]
    cases b q
    · exact (Amp.mulZ_one (ψ b)).symm
    · exact Amp.equiv_refl _
  | S q =>
    simp only [evalGate, classifyGate]
    cases b q
    · exact (Amp.mulZ_one (ψ b)).symm
    · exact Amp.equiv_refl _
  | T q =>
    simp only [evalGate, classifyGate]
    cases b q
    · exact (Amp.mulZ_one (ψ b)).symm
    · exact Amp.equiv_refl _
  | CZ a bq =>
    simp only [evalGate, classifyGate]
    by_cases h : a = bq
    · simp only [h, ite_true]; exact (Amp.mulZ_one (ψ b)).symm
    · simp only [h, ite_false]
      cases b a && b bq
      · exact (Amp.mulZ_one (ψ b)).symm
      · exact Amp.equiv_refl _
  | H q => exact Amp.equiv_refl _

private theorem perm_other {n : Nat} (g : Gate n) (f : Basis n → Basis n)
    (hcls : classifyGate g = .perm f) (x : Fin n)
    (hx : (gateQubits g).all (fun q => q != x) = true) (b : Basis n) :
    f b x = b x := by
  cases g <;> simp only [classifyGate, reduceCtorEq, GateClass.perm.injEq] at hcls
  · subst hcls
    simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true, bne_iff_ne] at hx
    exact flipBit_other b _ x (Ne.symm hx)
  · subst hcls
    dsimp only
    simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hx
    split
    · rfl
    · split
      · exact flipBit_other b _ x (Ne.symm hx.2)
      · rfl
  · subst hcls
    simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hx
    exact swapBits_other b _ _ x (Ne.symm hx.1) (Ne.symm hx.2)

private theorem perm_setBit_comm {n : Nat} (g : Gate n) (f : Basis n → Basis n)
    (hcls : classifyGate g = .perm f) (x : Fin n) (v : Bool)
    (hx : (gateQubits g).all (fun q => q != x) = true) (b : Basis n) :
    f (setBit b x v) = setBit (f b) x v := by
  cases g <;> simp only [classifyGate, reduceCtorEq, GateClass.perm.injEq] at hcls
  · subst hcls
    dsimp only
    simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true, bne_iff_ne] at hx
    unfold flipBit
    rw [setBit_other b x _ v hx, setBit_comm b x _ v _ (Ne.symm hx)]
  · subst hcls
    dsimp only
    simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hx
    rename_i c t
    by_cases hct : c = t
    · simp only [hct, ite_true]
    · simp only [hct, ite_false, setBit_other b x c v hx.1]
      cases b c
      · simp
      · simp only [ite_true]
        unfold flipBit
        rw [setBit_other b x t v hx.2, setBit_comm b x t v (!(b t)) (Ne.symm hx.2)]
  · subst hcls
    dsimp only
    simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hx
    exact (setBit_swapBits_comm b _ _ x v (Ne.symm hx.1) (Ne.symm hx.2)).symm

private theorem perm_flipBit_comm {n : Nat} (g : Gate n) (f : Basis n → Basis n)
    (hcls : classifyGate g = .perm f) (x : Fin n)
    (hx : (gateQubits g).all (fun q => q != x) = true) (b : Basis n) :
    f (flipBit b x) = flipBit (f b) x := by
  unfold flipBit
  rw [perm_other g f hcls x hx b]
  exact perm_setBit_comm g f hcls x (!(b x)) hx b

private theorem phase_eq_of_support {n : Nat} (g : Gate n) (p : Basis n → ZOmega)
    (hcls : classifyGate g = .phase p) (b1 b2 : Basis n)
    (heq : ∀ q ∈ gateQubits g, b1 q = b2 q) :
    p b1 = p b2 := by
  cases g <;> simp only [classifyGate, reduceCtorEq, GateClass.phase.injEq] at hcls
  · subst hcls; dsimp only; simp only [gateQubits, List.mem_singleton] at heq; rw [heq _ rfl]
  · subst hcls; dsimp only; simp only [gateQubits, List.mem_singleton] at heq; rw [heq _ rfl]
  · subst hcls; dsimp only; simp only [gateQubits, List.mem_singleton] at heq; rw [heq _ rfl]
  · subst hcls; dsimp only
    rename_i a bq
    have ha : b1 a = b2 a := heq a (by simp [gateQubits])
    have hb : b1 bq = b2 bq := heq bq (by simp [gateQubits])
    rw [ha, hb]

private theorem perm_perm_comm {n : Nat} (g1 g2 : Gate n) (f1 f2 : Basis n → Basis n)
    (h1 : classifyGate g1 = .perm f1) (h2 : classifyGate g2 = .perm f2)
    (hdisj : gatesDisjoint g1 g2 = true) (b : Basis n) :
    f1 (f2 b) = f2 (f1 b) := by
  have hq : ∀ q ∈ gateQubits g1, (gateQubits g2).all (fun q2 => q2 != q) = true := by
    intro q hq1
    unfold gatesDisjoint at hdisj
    simp only [List.all_eq_true, bne_iff_ne] at hdisj ⊢
    intro q2 hq2
    exact Ne.symm (hdisj q hq1 q2 hq2)
  cases g1 <;> simp only [classifyGate, reduceCtorEq, GateClass.perm.injEq] at h1
  · subst h1
    exact (perm_flipBit_comm g2 f2 h2 _ (hq _ (by simp [gateQubits])) b).symm
  · subst h1
    rename_i c t
    have hc := hq c (by simp [gateQubits])
    have ht := hq t (by simp [gateQubits])
    by_cases hct : c = t
    · simp only [hct, ite_true]
    · simp only [hct, ite_false, perm_other g2 f2 h2 c hc b]
      cases b c
      · simp
      · simp only [ite_true]
        exact (perm_flipBit_comm g2 f2 h2 t ht b).symm
  · subst h1
    rename_i a1 b1
    cases g2 <;> simp only [classifyGate, reduceCtorEq, GateClass.perm.injEq] at h2
    · subst h2
      rename_i q2
      unfold gatesDisjoint at hdisj
      simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      exact (flipBit_swapBits_comm b a1 b1 q2 (Ne.symm hdisj.1) (Ne.symm hdisj.2)).symm
    · subst h2
      rename_i c2 t2
      unfold gatesDisjoint at hdisj
      simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      by_cases hct : c2 = t2
      · simp only [hct, ite_true]
      · simp only [hct, ite_false, swapBits_other b a1 b1 c2 (Ne.symm hdisj.1.1) (Ne.symm hdisj.2.1)]
        cases b c2
        · simp
        · simp only [ite_true]
          exact (flipBit_swapBits_comm b a1 b1 t2 (Ne.symm hdisj.1.2) (Ne.symm hdisj.2.2)).symm
    · subst h2
      rename_i a2 b2
      unfold gatesDisjoint at hdisj
      simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hdisj
      exact (swapBits_swapBits_comm b a2 b2 a1 b1
        (Ne.symm hdisj.1.1) (Ne.symm hdisj.2.1) (Ne.symm hdisj.1.2) (Ne.symm hdisj.2.2))

private theorem evalGate_perm_eq {n : Nat} (g : Gate n) (f : Basis n → Basis n)
    (hcls : classifyGate g = .perm f) (ψ : State n) (b : Basis n) :
    evalGate g ψ b ≈ ψ (f b) := by
  have h := evalGate_eq_class g ψ b; rw [hcls] at h; exact h

private theorem evalGate_phase_eq {n : Nat} (g : Gate n) (p : Basis n → ZOmega)
    (hcls : classifyGate g = .phase p) (ψ : State n) (b : Basis n) :
    evalGate g ψ b ≈ Amp.mulZ (p b) (ψ b) := by
  have h := evalGate_eq_class g ψ b; rw [hcls] at h; exact h

private theorem evalGate_had_eq {n : Nat} (g : Gate n) (q : Fin n)
    (hcls : classifyGate g = .had q) (ψ : State n) (b : Basis n) :
    evalGate g ψ b ≈
      (if b q then Amp.mulInvSqrt2 (Amp.sub (ψ (setBit b q false)) (ψ (setBit b q true)))
              else Amp.mulInvSqrt2 (Amp.add (ψ (setBit b q false)) (ψ (setBit b q true)))) := by
  have h := evalGate_eq_class g ψ b; rw [hcls] at h; exact h

private theorem classify_had_eq {n : Nat} (g : Gate n) (q : Fin n)
    (h : classifyGate g = .had q) : g = Gate.H q := by
  cases g <;> simp only [classifyGate, reduceCtorEq, GateClass.had.injEq] at h
  subst h; rfl

/-- **Disjoint-Gate Commutation Theorem (`disjoint_gates_commute`):**
    ANY two gates `g1, g2` acting on disjoint qubits (`gatesDisjoint g1 g2 = true`) commute
    exactly across all `2^n` computational basis states — enabling verified ASAP parallel
    layer compaction for arbitrary `n`-qubit circuits! -/
theorem disjoint_gates_commute {n : Nat} (g1 g2 : Gate n)
    (h : gatesDisjoint g1 g2 = true) :
    [g1, g2] ≡ [g2, g1] := by
  intro ψ b
  simp only [evalCircuit]
  have hsymm : gatesDisjoint g2 g1 = true := gatesDisjoint_symm g1 g2 h
  cases h1 : classifyGate g1 with
  | perm f1 =>
    cases h2 : classifyGate g2 with
    | perm f2 =>
      have l1 := evalGate_perm_eq g2 f2 h2 (evalGate g1 ψ) b
      have l2 := evalGate_perm_eq g1 f1 h1 ψ (f2 b)
      have r1 := evalGate_perm_eq g1 f1 h1 (evalGate g2 ψ) b
      have r2 := evalGate_perm_eq g2 f2 h2 ψ (f1 b)
      have hcomm := perm_perm_comm g1 g2 f1 f2 h1 h2 h b
      have hmid : ψ (f1 (f2 b)) ≈ ψ (f2 (f1 b)) := by rw [hcomm]; exact Amp.equiv_refl _
      exact Amp.equiv_trans l1 (Amp.equiv_trans l2 (Amp.equiv_trans hmid (Amp.equiv_trans r2.symm r1.symm)))
    | phase p2 =>
      have l1 := evalGate_phase_eq g2 p2 h2 (evalGate g1 ψ) b
      have l2 := Amp.mulZ_congr (p2 b) (evalGate_perm_eq g1 f1 h1 ψ b)
      have r1 := evalGate_perm_eq g1 f1 h1 (evalGate g2 ψ) b
      have r2 := evalGate_phase_eq g2 p2 h2 ψ (f1 b)
      have hp : p2 (f1 b) = p2 b := phase_eq_of_support g2 p2 h2 (f1 b) b (by
        intro q hq
        apply perm_other g1 f1 h1 q
        unfold gatesDisjoint at h
        simp only [List.all_eq_true, bne_iff_ne] at h ⊢
        intro q1 hq1; exact h q1 hq1 q hq)
      rw [hp] at r2
      exact Amp.equiv_trans l1 (Amp.equiv_trans l2 (Amp.equiv_trans r2.symm r1.symm))
    | had q2 =>
      have hg2 : g2 = Gate.H q2 := classify_had_eq g2 q2 h2
      have hq2 : (gateQubits g1).all (fun q1 => q1 != q2) = true := by
        rw [hg2] at h
        unfold gatesDisjoint at h
        simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true] at h
        exact h
      have l1 := evalGate_had_eq g2 q2 h2 (evalGate g1 ψ) b
      have l_f := evalGate_perm_eq g1 f1 h1 ψ (setBit b q2 false)
      have l_t := evalGate_perm_eq g1 f1 h1 ψ (setBit b q2 true)
      have r1 := evalGate_perm_eq g1 f1 h1 (evalGate g2 ψ) b
      have r2 := evalGate_had_eq g2 q2 h2 ψ (f1 b)
      rw [perm_other g1 f1 h1 q2 hq2 b] at r2
      rw [perm_setBit_comm g1 f1 h1 q2 false hq2 b] at l_f
      rw [perm_setBit_comm g1 f1 h1 q2 true hq2 b] at l_t
      cases hb : b q2
      · simp only [hb, Bool.false_eq_true, ite_false] at l1 r2
        exact Amp.equiv_trans l1
          (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.add_congr l_f l_t))
            (Amp.equiv_trans r2.symm r1.symm))
      · simp only [hb, ite_true] at l1 r2
        exact Amp.equiv_trans l1
          (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.sub_congr l_f l_t))
            (Amp.equiv_trans r2.symm r1.symm))
  | phase p1 =>
    cases h2 : classifyGate g2 with
    | perm f2 =>
      have l1 := evalGate_perm_eq g2 f2 h2 (evalGate g1 ψ) b
      have l2 := evalGate_phase_eq g1 p1 h1 ψ (f2 b)
      have r1 := evalGate_phase_eq g1 p1 h1 (evalGate g2 ψ) b
      have r2 := Amp.mulZ_congr (p1 b) (evalGate_perm_eq g2 f2 h2 ψ b)
      have hp : p1 (f2 b) = p1 b := phase_eq_of_support g1 p1 h1 (f2 b) b (by
        intro q hq
        apply perm_other g2 f2 h2 q
        unfold gatesDisjoint at hsymm
        simp only [List.all_eq_true, bne_iff_ne] at hsymm ⊢
        intro q2 hq2; exact hsymm q2 hq2 q hq)
      rw [hp] at l2
      exact Amp.equiv_trans l1 (Amp.equiv_trans l2 (Amp.equiv_trans r2.symm r1.symm))
    | phase p2 =>
      have l1 := evalGate_phase_eq g2 p2 h2 (evalGate g1 ψ) b
      have l2 := Amp.mulZ_congr (p2 b) (evalGate_phase_eq g1 p1 h1 ψ b)
      have r1 := evalGate_phase_eq g1 p1 h1 (evalGate g2 ψ) b
      have r2 := Amp.mulZ_congr (p1 b) (evalGate_phase_eq g2 p2 h2 ψ b)
      have hm1 := Amp.mulZ_mulZ (p2 b) (p1 b) (ψ b)
      have hm2 := Amp.mulZ_mulZ (p1 b) (p2 b) (ψ b)
      rw [ZOmega.mul_comm (p2 b) (p1 b)] at hm1
      exact Amp.equiv_trans l1
        (Amp.equiv_trans l2
          (Amp.equiv_trans hm1 (Amp.equiv_trans hm2.symm (Amp.equiv_trans r2.symm r1.symm))))
    | had q2 =>
      have hg2 : g2 = Gate.H q2 := classify_had_eq g2 q2 h2
      have hq2 : ∀ q ∈ gateQubits g1, q ≠ q2 := by
        rw [hg2] at h
        unfold gatesDisjoint at h
        simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true,
                   List.all_eq_true, bne_iff_ne] at h
        exact h
      have hpF : p1 (setBit b q2 false) = p1 b := phase_eq_of_support g1 p1 h1 _ b (fun q hq =>
        setBit_other b q2 q false (hq2 q hq))
      have hpT : p1 (setBit b q2 true) = p1 b := phase_eq_of_support g1 p1 h1 _ b (fun q hq =>
        setBit_other b q2 q true (hq2 q hq))
      have l1 := evalGate_had_eq g2 q2 h2 (evalGate g1 ψ) b
      have l_f := evalGate_phase_eq g1 p1 h1 ψ (setBit b q2 false); rw [hpF] at l_f
      have l_t := evalGate_phase_eq g1 p1 h1 ψ (setBit b q2 true); rw [hpT] at l_t
      have r1 := evalGate_phase_eq g1 p1 h1 (evalGate g2 ψ) b
      have r2 := Amp.mulZ_congr (p1 b) (evalGate_had_eq g2 q2 h2 ψ b)
      cases hb : b q2
      · simp only [hb, Bool.false_eq_true, ite_false] at l1 r2
        have hstep := Amp.equiv_trans
          (Amp.mulInvSqrt2_congr (Amp.add_congr l_f l_t))
          (Amp.equiv_trans (Amp.mulInvSqrt2_congr (amp_mulZ_add (p1 b) _ _).symm)
            (amp_mulZ_mulInvSqrt2 (p1 b) _).symm)
        exact Amp.equiv_trans l1 (Amp.equiv_trans hstep (Amp.equiv_trans r2.symm r1.symm))
      · simp only [hb, ite_true] at l1 r2
        have hstep := Amp.equiv_trans
          (Amp.mulInvSqrt2_congr (Amp.sub_congr l_f l_t))
          (Amp.equiv_trans (Amp.mulInvSqrt2_congr (amp_mulZ_sub (p1 b) _ _).symm)
            (amp_mulZ_mulInvSqrt2 (p1 b) _).symm)
        exact Amp.equiv_trans l1 (Amp.equiv_trans hstep (Amp.equiv_trans r2.symm r1.symm))
  | had q1 =>
    have hg1 : g1 = Gate.H q1 := classify_had_eq g1 q1 h1
    cases h2 : classifyGate g2 with
    | perm f2 =>
      have hq1 : (gateQubits g2).all (fun q2 => q2 != q1) = true := by
        rw [hg1] at hsymm
        unfold gatesDisjoint at hsymm
        simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true] at hsymm
        exact hsymm
      have l1 := evalGate_perm_eq g2 f2 h2 (evalGate g1 ψ) b
      have l2 := evalGate_had_eq g1 q1 h1 ψ (f2 b)
      rw [perm_other g2 f2 h2 q1 hq1 b] at l2
      have r1 := evalGate_had_eq g1 q1 h1 (evalGate g2 ψ) b
      have r_f := evalGate_perm_eq g2 f2 h2 ψ (setBit b q1 false)
      have r_t := evalGate_perm_eq g2 f2 h2 ψ (setBit b q1 true)
      rw [perm_setBit_comm g2 f2 h2 q1 false hq1 b] at r_f
      rw [perm_setBit_comm g2 f2 h2 q1 true hq1 b] at r_t
      cases hb : b q1
      · simp only [hb, Bool.false_eq_true, ite_false] at l2 r1
        exact Amp.equiv_trans l1
          (Amp.equiv_trans l2
            (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.add_congr r_f.symm r_t.symm)) r1.symm))
      · simp only [hb, ite_true] at l2 r1
        exact Amp.equiv_trans l1
          (Amp.equiv_trans l2
            (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.sub_congr r_f.symm r_t.symm)) r1.symm))
    | phase p2 =>
      have hq1 : ∀ q ∈ gateQubits g2, q ≠ q1 := by
        rw [hg1] at hsymm
        unfold gatesDisjoint at hsymm
        simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true,
                   List.all_eq_true, bne_iff_ne] at hsymm
        exact hsymm
      have hpF : p2 (setBit b q1 false) = p2 b := phase_eq_of_support g2 p2 h2 _ b (fun q hq =>
        setBit_other b q1 q false (hq1 q hq))
      have hpT : p2 (setBit b q1 true) = p2 b := phase_eq_of_support g2 p2 h2 _ b (fun q hq =>
        setBit_other b q1 q true (hq1 q hq))
      have l1 := evalGate_phase_eq g2 p2 h2 (evalGate g1 ψ) b
      have l2 := Amp.mulZ_congr (p2 b) (evalGate_had_eq g1 q1 h1 ψ b)
      have r1 := evalGate_had_eq g1 q1 h1 (evalGate g2 ψ) b
      have r_f := evalGate_phase_eq g2 p2 h2 ψ (setBit b q1 false); rw [hpF] at r_f
      have r_t := evalGate_phase_eq g2 p2 h2 ψ (setBit b q1 true); rw [hpT] at r_t
      cases hb : b q1
      · simp only [hb, Bool.false_eq_true, ite_false] at l2 r1
        have hstep := Amp.equiv_trans
          (amp_mulZ_mulInvSqrt2 (p2 b) _)
          (Amp.equiv_trans (Amp.mulInvSqrt2_congr (amp_mulZ_add (p2 b) _ _))
            (Amp.mulInvSqrt2_congr (Amp.add_congr r_f.symm r_t.symm)))
        exact Amp.equiv_trans l1 (Amp.equiv_trans l2 (Amp.equiv_trans hstep r1.symm))
      · simp only [hb, ite_true] at l2 r1
        have hstep := Amp.equiv_trans
          (amp_mulZ_mulInvSqrt2 (p2 b) _)
          (Amp.equiv_trans (Amp.mulInvSqrt2_congr (amp_mulZ_sub (p2 b) _ _))
            (Amp.mulInvSqrt2_congr (Amp.sub_congr r_f.symm r_t.symm)))
        exact Amp.equiv_trans l1 (Amp.equiv_trans l2 (Amp.equiv_trans hstep r1.symm))
    | had q2 =>
      have hg2 : g2 = Gate.H q2 := classify_had_eq g2 q2 h2
      have hne : q1 ≠ q2 := by
        rw [hg1, hg2] at h
        unfold gatesDisjoint at h
        simp only [gateQubits, List.all_cons, List.all_nil, Bool.and_true, bne_iff_ne] at h
        exact h
      have hne' : q2 ≠ q1 := Ne.symm hne
      have l1 := evalGate_had_eq g2 q2 h2 (evalGate g1 ψ) b
      have lf := evalGate_had_eq g1 q1 h1 ψ (setBit b q2 false)
      have lt := evalGate_had_eq g1 q1 h1 ψ (setBit b q2 true)
      rw [setBit_other b q2 q1 false hne] at lf
      rw [setBit_other b q2 q1 true hne] at lt
      have r1 := evalGate_had_eq g1 q1 h1 (evalGate g2 ψ) b
      have rf := evalGate_had_eq g2 q2 h2 ψ (setBit b q1 false)
      have rt := evalGate_had_eq g2 q2 h2 ψ (setBit b q1 true)
      rw [setBit_other b q1 q2 false hne'] at rf
      rw [setBit_other b q1 q2 true hne'] at rt
      have hc00 : setBit (setBit b q1 false) q2 false = setBit (setBit b q2 false) q1 false :=
        setBit_comm b q1 q2 false false hne
      have hc01 : setBit (setBit b q1 false) q2 true = setBit (setBit b q2 true) q1 false :=
        setBit_comm b q1 q2 false true hne
      have hc10 : setBit (setBit b q1 true) q2 false = setBit (setBit b q2 false) q1 true :=
        setBit_comm b q1 q2 true false hne
      have hc11 : setBit (setBit b q1 true) q2 true = setBit (setBit b q2 true) q1 true :=
        setBit_comm b q1 q2 true true hne
      rw [hc00, hc01] at rf
      rw [hc10, hc11] at rt
      cases hq1v : b q1 <;> cases hq2v : b q2
      · simp only [hq1v, hq2v, Bool.false_eq_true, ite_false] at l1 lf lt r1 rf rt
        exact Amp.equiv_trans l1
          (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.add_congr lf lt))
            (Amp.equiv_trans (amp_mulInvSqrt2_add_add_swap _ _ _ _)
              (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.add_congr rf.symm rt.symm)) r1.symm)))
      · simp only [hq1v, hq2v, Bool.false_eq_true, ite_false, ite_true] at l1 lf lt r1 rf rt
        exact Amp.equiv_trans l1
          (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.sub_congr lf lt))
            (Amp.equiv_trans (amp_mulInvSqrt2_sub_add_swap _ _ _ _)
              (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.add_congr rf.symm rt.symm)) r1.symm)))
      · simp only [hq1v, hq2v, Bool.false_eq_true, ite_false, ite_true] at l1 lf lt r1 rf rt
        exact Amp.equiv_trans l1
          (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.add_congr lf lt))
            (Amp.equiv_trans (amp_mulInvSqrt2_add_sub_swap _ _ _ _)
              (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.sub_congr rf.symm rt.symm)) r1.symm)))
      · simp only [hq1v, hq2v, ite_true] at l1 lf lt r1 rf rt
        exact Amp.equiv_trans l1
          (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.sub_congr lf lt))
            (Amp.equiv_trans (amp_mulInvSqrt2_sub_sub_swap _ _ _ _)
              (Amp.equiv_trans (Amp.mulInvSqrt2_congr (Amp.sub_congr rf.symm rt.symm)) r1.symm)))

/-! ## Section 4: Verified ASAP Parallel Layer Compactor & Batch DD Injector -/

/-- Insert `(layer, gate)` into a reverse-ordered scheduled list by bubbling left across
    earlier gates ONLY when `item.1 < prev.1 && gatesDisjoint prev.2 item.2 = true`.
    Sound for ANY external/untrusted layer schedule! -/
def bubbleInRev {n : Nat} (item : Nat × Gate n) : List (Nat × Gate n) → List (Nat × Gate n)
  | [] => [item]
  | prev :: rest =>
    if item.1 < prev.1 && gatesDisjoint prev.2 item.2 then
      prev :: bubbleInRev item rest
    else
      item :: prev :: rest

def revToCircuit {n : Nat} (rev : List (Nat × Gate n)) : Circuit n :=
  (rev.map Prod.snd).reverse

private theorem revToCircuit_cons {n : Nat} (item : Nat × Gate n) (rev : List (Nat × Gate n)) :
    revToCircuit (item :: rev) = revToCircuit rev ++ [item.2] := by
  simp [revToCircuit]

theorem bubbleInRev_equiv {n : Nat} (item : Nat × Gate n) (rev : List (Nat × Gate n)) :
    revToCircuit (bubbleInRev item rev) ≡ revToCircuit rev ++ [item.2] := by
  induction rev with
  | nil => exact CircuitEquiv.refl [item.2]
  | cons prev rest ih =>
    unfold bubbleInRev
    split
    · rename_i hcond
      have hdisj : gatesDisjoint prev.2 item.2 = true := (Bool.and_eq_true _ _ ▸ hcond).2
      rw [revToCircuit_cons, revToCircuit_cons]
      have hstep1 : revToCircuit (bubbleInRev item rest) ++ [prev.2] ≡
                    (revToCircuit rest ++ [item.2]) ++ [prev.2] :=
        CircuitEquiv.append ih (CircuitEquiv.refl [prev.2])
      have hswap : [item.2, prev.2] ≡ [prev.2, item.2] :=
        (disjoint_gates_commute prev.2 item.2 hdisj).symm
      have hstep2 : revToCircuit rest ++ [item.2, prev.2] ≡
                    revToCircuit rest ++ [prev.2, item.2] :=
        CircuitEquiv.append (CircuitEquiv.refl _) hswap
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        CircuitEquiv.trans hstep1 (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hstep2)
    · rw [revToCircuit_cons]
      exact CircuitEquiv.refl _

private theorem bubbleInRev_hardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n))
    (item : Nat × Gate n) (rev : List (Nat × Gate n))
    (hitem : gateHardwareValid liveEdges item.2 = true)
    (hrev : hardwareValid liveEdges (revToCircuit rev) = true) :
    hardwareValid liveEdges (revToCircuit (bubbleInRev item rev)) = true := by
  induction rev with
  | nil =>
    simp [bubbleInRev, revToCircuit, hardwareValid, hitem]
  | cons prev rest ih =>
    rw [revToCircuit_cons] at hrev
    simp only [hardwareValid, List.all_append, List.all_cons, List.all_nil,
               Bool.and_true, Bool.and_eq_true] at hrev
    unfold bubbleInRev
    split
    · rw [revToCircuit_cons]
      simp only [hardwareValid, List.all_append, List.all_cons, List.all_nil,
                 Bool.and_true, Bool.and_eq_true]
      exact ⟨ih hrev.1, hrev.2⟩
    · rw [revToCircuit_cons, revToCircuit_cons]
      simp only [hardwareValid, List.all_append, List.all_cons, List.all_nil,
                 Bool.and_true, Bool.and_eq_true]
      exact ⟨hrev, hitem⟩

/-- Verified ASAP compactor from an externally-annotated `(asapLayer, gate)` stream. -/
def asapSortTaggedGo {n : Nat} (acc : List (Nat × Gate n)) :
    List (Nat × Gate n) → List (Nat × Gate n)
  | [] => acc
  | item :: rest => asapSortTaggedGo (bubbleInRev item acc) rest

def asapSortTagged {n : Nat} (tagged : List (Nat × Gate n)) : Circuit n :=
  revToCircuit (asapSortTaggedGo [] tagged)

private theorem asapSortTaggedGo_equiv {n : Nat}
    (acc : List (Nat × Gate n)) (rest : List (Nat × Gate n)) :
    revToCircuit (asapSortTaggedGo acc rest) ≡ revToCircuit acc ++ rest.map Prod.snd := by
  induction rest generalizing acc with
  | nil =>
    simp only [asapSortTaggedGo, List.map_nil, List.append_nil]
    exact CircuitEquiv.refl _
  | cons item tl ih =>
    simp only [asapSortTaggedGo, List.map_cons]
    have h1 := ih (bubbleInRev item acc)
    have h2 := CircuitEquiv.append (bubbleInRev_equiv item acc) (CircuitEquiv.refl (tl.map Prod.snd))
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      CircuitEquiv.trans h1 h2

/-- **Soundness of Verified ASAP Compaction:**
    For ANY `n`-qubit tagged gate list, `asapSortTagged tagged` is unitarily equivalent
    to the original circuit `tagged.map Prod.snd` (zero trust in layer numbers!). -/
theorem asapSortTagged_equiv {n : Nat} (tagged : List (Nat × Gate n)) :
    asapSortTagged tagged ≡ tagged.map Prod.snd := by
  unfold asapSortTagged
  simpa only [revToCircuit, List.map_nil, List.reverse_nil, List.nil_append] using
    asapSortTaggedGo_equiv [] tagged

private theorem asapSortTaggedGo_hardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n))
    (acc rest : List (Nat × Gate n))
    (hacc : hardwareValid liveEdges (revToCircuit acc) = true)
    (hrest : hardwareValid liveEdges (rest.map Prod.snd) = true) :
    hardwareValid liveEdges (revToCircuit (asapSortTaggedGo acc rest)) = true := by
  induction rest generalizing acc with
  | nil => exact hacc
  | cons item tl ih =>
    simp only [List.map_cons, hardwareValid, List.all_cons, Bool.and_eq_true] at hrest
    exact ih (bubbleInRev item acc)
      (bubbleInRev_hardwareValid liveEdges item acc hrest.1 hacc) hrest.2

theorem asapSortTagged_hardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n))
    (tagged : List (Nat × Gate n))
    (h : hardwareValid liveEdges (tagged.map Prod.snd) = true) :
    hardwareValid liveEdges (asapSortTagged tagged) = true :=
  asapSortTaggedGo_hardwareValid liveEdges [] tagged rfl h

/-- Lookup current earliest available layer for qubit `q` in an association list. -/
def lookupLayer {n : Nat} (q : Fin n) : List (Fin n × Nat) → Nat
  | [] => 0
  | (k, v) :: rest => if k == q then v else lookupLayer q rest

def updateLayer {n : Nat} (q : Fin n) (v : Nat) : List (Fin n × Nat) → List (Fin n × Nat)
  | [] => [(q, v)]
  | (k, old) :: rest => if k == q then (k, v) :: rest else (k, old) :: updateLayer q v rest

def maxLayerFor {n : Nat} (env : List (Fin n × Nat)) : List (Fin n) → Nat
  | [] => 0
  | q :: qs => Nat.max (lookupLayer q env) (maxLayerFor env qs)

def updateLayersFor {n : Nat} (v : Nat) (env : List (Fin n × Nat)) :
    List (Fin n) → List (Fin n × Nat)
  | [] => env
  | q :: qs => updateLayersFor v (updateLayer q v env) qs

def tagASAPGo {n : Nat} (env : List (Fin n × Nat)) : Circuit n → List (Nat × Gate n)
  | [] => []
  | g :: gs =>
    let qs := gateQubits g
    let layer := maxLayerFor env qs
    (layer, g) :: tagASAPGo (updateLayersFor (layer + 1) env qs) gs

private theorem tagASAPGo_map_snd {n : Nat} (env : List (Fin n × Nat)) (c : Circuit n) :
    (tagASAPGo env c).map Prod.snd = c := by
  induction c generalizing env with
  | nil => rfl
  | cons g gs ih => simp only [tagASAPGo, List.map_cons, ih]

/-- **Self-Contained Verified ASAP Parallel Layer Compactor:**
    Computes exact ASAP layer for every gate and compacts the circuit using only
    proved disjoint-gate commutations. -/
def asapCompact {n : Nat} (c : Circuit n) : Circuit n :=
  asapSortTagged (tagASAPGo [] c)

theorem asapCompact_equiv {n : Nat} (c : Circuit n) :
    asapCompact c ≡ c := by
  unfold asapCompact
  have h := asapSortTagged_equiv (tagASAPGo [] c)
  rwa [tagASAPGo_map_snd] at h

theorem asapCompact_hardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n)) (c : Circuit n)
    (h : hardwareValid liveEdges c = true) :
    hardwareValid liveEdges (asapCompact c) = true := by
  unfold asapCompact
  apply asapSortTagged_hardwareValid
  rwa [tagASAPGo_map_snd]

/-! ## Section 5: Batch Verified Dynamical Decoupling Injector -/

/-- Supported formally-verified zero-global-phase DD sequence families. -/
inductive DDSeqKind where
  | xx
  | zz
  | xzzx
  | xy8
  | xy8S
  deriving DecidableEq, Repr

/-- Expand a `DDSeqKind` on qubit `q` into its concrete Clifford gate sequence. -/
def ddCircuit {n : Nat} (kind : DDSeqKind) (q : Fin n) : Circuit n :=
  match kind with
  | .xx   => [Gate.X q, Gate.X q]
  | .zz   => [Gate.Z q, Gate.Z q]
  | .xzzx => [Gate.X q, Gate.Z q, Gate.Z q, Gate.X q]
  | .xy8  => [Gate.X q, Gate.Z q, Gate.X q, Gate.Z q, Gate.X q, Gate.Z q, Gate.X q, Gate.Z q]
  | .xy8S => ddXY8SBasis q

theorem ddCircuit_equiv_nil {n : Nat} (kind : DDSeqKind) (q : Fin n) :
    ddCircuit kind q ≡ [] := by
  cases kind with
  | xx   => exact dd_xx_equiv q
  | zz   => exact dd_zz_equiv q
  | xzzx => exact dd_xzzx_equiv q
  | xy8  => exact dd_xy8_equiv q
  | xy8S => exact dd_xy8_s_basis q

theorem ddCircuit_hardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n))
    (kind : DDSeqKind) (q : Fin n) :
    hardwareValid liveEdges (ddCircuit kind q) = true := by
  cases kind <;> rfl

/-- Expand a batch of parallel DD insertions on idle spectator qubits. -/
def ddBatch {n : Nat} : List (DDSeqKind × Fin n) → Circuit n
  | [] => []
  | (kind, q) :: rest => ddCircuit kind q ++ ddBatch rest

theorem ddBatch_equiv_nil {n : Nat} (batch : List (DDSeqKind × Fin n)) :
    ddBatch batch ≡ [] := by
  induction batch with
  | nil => exact CircuitEquiv.refl []
  | cons p rest ih =>
    rcases p with ⟨kind, q⟩
    simpa only [ddBatch, List.append_nil] using
      CircuitEquiv.append (ddCircuit_equiv_nil kind q) ih

theorem ddBatch_hardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n))
    (batch : List (DDSeqKind × Fin n)) :
    hardwareValid liveEdges (ddBatch batch) = true := by
  induction batch with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨kind, q⟩
    simp only [ddBatch, hardwareValid, List.all_append, Bool.and_eq_true]
    exact ⟨ddCircuit_hardwareValid liveEdges kind q, ih⟩

/-- Interleave circuit segments with batches of verified DD sequences. -/
def injectDDChunks {n : Nat} : List (Circuit n × List (DDSeqKind × Fin n)) → Circuit n
  | [] => []
  | (seg, dds) :: rest => seg ++ ddBatch dds ++ injectDDChunks rest

/-- Strip all injected DD sequences to recover the underlying logical circuit. -/
def stripDDChunks {n : Nat} : List (Circuit n × List (DDSeqKind × Fin n)) → Circuit n
  | [] => []
  | (seg, _) :: rest => seg ++ stripDDChunks rest

/-- **Batch DD Injection Equivalence Theorem:**
    Injecting ANY number of `XX`/`ZZ`/`XZZX`/`XY8`/`XY8-S` DD batches into ANY idle
    windows across an `n`-qubit circuit preserves exact `2^n` unitary equivalence! -/
theorem injectDDChunks_equiv {n : Nat}
    (chunks : List (Circuit n × List (DDSeqKind × Fin n))) :
    injectDDChunks chunks ≡ stripDDChunks chunks := by
  induction chunks with
  | nil => exact CircuitEquiv.refl []
  | cons hd tl ih =>
    rcases hd with ⟨seg, dds⟩
    simp only [injectDDChunks, stripDDChunks]
    have h1 : seg ++ ddBatch dds ++ injectDDChunks tl ≡
              seg ++ [] ++ stripDDChunks tl :=
      CircuitEquiv.append (CircuitEquiv.append (CircuitEquiv.refl seg) (ddBatch_equiv_nil dds)) ih
    simpa only [List.append_nil] using h1

theorem injectDDChunks_hardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n))
    (chunks : List (Circuit n × List (DDSeqKind × Fin n)))
    (h : hardwareValid liveEdges (stripDDChunks chunks) = true) :
    hardwareValid liveEdges (injectDDChunks chunks) = true := by
  induction chunks with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨seg, dds⟩
    simp only [stripDDChunks, hardwareValid, List.all_append, Bool.and_eq_true] at h
    simp only [injectDDChunks, hardwareValid, List.all_append, Bool.and_eq_true]
    exact ⟨⟨h.1, ddBatch_hardwareValid liveEdges dds⟩, ih h.2⟩

/-- **Combined ASAP + DD End-to-End Verification Theorem:**
    Certifies that compacting `orig` via verified ASAP disjoint-gate commutation AND
    injecting arbitrary `XX`/`XY8` DD batches preserves exact `2^n` unitary equivalence. -/
theorem asap_plus_dd_equiv {n : Nat} (orig : Circuit n)
    (tagged : List (Nat × Gate n))
    (chunks : List (Circuit n × List (DDSeqKind × Fin n)))
    (htag : tagged.map Prod.snd = orig)
    (hstrip : stripDDChunks chunks = asapSortTagged tagged) :
    orig ≡ injectDDChunks chunks := by
  have hAsap : asapSortTagged tagged ≡ orig := by
    rw [← htag]; exact asapSortTagged_equiv tagged
  have hDD : injectDDChunks chunks ≡ asapSortTagged tagged := by
    rw [← hstrip]; exact injectDDChunks_equiv chunks
  exact CircuitEquiv.trans hAsap.symm hDD.symm

/-! ## Section 6: Concrete 127-Qubit IBM Eagle DD + ASAP Depth-Compacted Certificate -/

abbrev EagleN : Nat := 127

private def q (k : Nat) (h : k < EagleN := by decide) : Fin EagleN := ⟨k, h⟩

/-- Live heavy-hex coupler subset on 127-qubit IBM Eagle (`FakeSherbrooke`). -/
def eagleLiveCouplers127 : List (Fin EagleN × Fin EagleN) :=
  [ (q 0, q 1), (q 1, q 2), (q 2, q 3), (q 3, q 4), (q 4, q 5),
    (q 10, q 11), (q 11, q 12), (q 12, q 13),
    (q 20, q 21), (q 21, q 22), (q 22, q 23),
    (q 40, q 41), (q 41, q 42),
    (q 60, q 61), (q 61, q 62),
    (q 80, q 81), (q 81, q 82),
    (q 100, q 101), (q 101, q 102),
    (q 120, q 121), (q 121, q 122), (q 122, q 123) ]

/-- Uncompacted 127-qubit circuit (sequentially serialized across disjoint heavy-hex islands,
    leaving spectator qubits idle during long entangling chains). -/
def orig127 : Circuit EagleN :=
  [ Gate.H (q 0), Gate.CX (q 0) (q 1), Gate.CX (q 1) (q 2), Gate.CX (q 2) (q 3),
    Gate.CX (q 3) (q 4), Gate.CX (q 4) (q 5),
    Gate.H (q 10), Gate.CX (q 10) (q 11), Gate.CX (q 11) (q 12), Gate.CX (q 12) (q 13),
    Gate.H (q 20), Gate.CX (q 20) (q 21), Gate.CX (q 21) (q 22), Gate.CX (q 22) (q 23),
    Gate.H (q 40), Gate.CX (q 40) (q 41), Gate.CX (q 41) (q 42),
    Gate.H (q 60), Gate.CX (q 60) (q 61), Gate.CX (q 61) (q 62),
    Gate.H (q 80), Gate.CX (q 80) (q 81), Gate.CX (q 81) (q 82),
    Gate.H (q 100), Gate.CX (q 100) (q 101), Gate.CX (q 101) (q 102),
    Gate.H (q 120), Gate.CX (q 120) (q 121), Gate.CX (q 121) (q 122), Gate.CX (q 122) (q 123) ]

/-- 16 verified `XX` and `XZ8` (`XY8`) dynamical decoupling sequences injected across
    idle spectator qubits on 127-qubit IBM Eagle after ASAP parallel layer compaction. -/
def dd16Batches : List (DDSeqKind × Fin EagleN) :=
  [ (.xx,  q 6),   (.xy8, q 7),   (.xx,  q 8),   (.xy8, q 9),
    (.xx,  q 15),  (.xy8, q 16),  (.xx,  q 30),  (.xy8, q 31),
    (.xx,  q 50),  (.xy8, q 51),  (.xx,  q 70),  (.xy8, q 71),
    (.xx,  q 90),  (.xy8, q 91),  (.xx,  q 110), (.xy8, q 125) ]

/-- Chunked ASAP-compacted 127-qubit circuit with 16 `XX` + `XZ8` DD sequences injected
    (80 DD pulses total across 16 idle spectator qubits). -/
def compactedChunks127 : List (Circuit EagleN × List (DDSeqKind × Fin EagleN)) :=
  [ (asapCompact orig127, dd16Batches) ]

def compactedWithDD127 : Circuit EagleN :=
  injectDDChunks compactedChunks127

/-- **Concrete 127-Qubit IBM Eagle DD + ASAP Certificate (`cert_127q_dd_asap`):**
    Machine-checked proof that compacting `orig127` into parallel ASAP layers AND
    injecting 16 `XX` and `XZ8` (`XY8`) dynamical decoupling sequences across idle
    spectator qubits preserves exact `2^127` unitary equivalence (`orig127 ≡ compactedWithDD127`)! -/
theorem cert_127q_dd_asap : orig127 ≡ compactedWithDD127 := by
  have hAsap : asapCompact orig127 ≡ orig127 := asapCompact_equiv orig127
  have hDD : compactedWithDD127 ≡ asapCompact orig127 := by
    unfold compactedWithDD127 compactedChunks127
    simpa only [stripDDChunks, List.append_nil] using
      injectDDChunks_equiv [(asapCompact orig127, dd16Batches)]
  exact CircuitEquiv.trans hAsap.symm hDD.symm

/-- Hardware-coupling validity of the 127-qubit ASAP-compacted + 16-DD-sequence circuit. -/
theorem cert_127q_dd_asap_hw :
    hardwareValid eagleLiveCouplers127 compactedWithDD127 = true := by
  unfold compactedWithDD127 compactedChunks127
  apply injectDDChunks_hardwareValid
  simp only [stripDDChunks, List.append_nil]
  apply asapCompact_hardwareValid
  decide

end QuantumJIT.DynamicalDecoupling
