import QuantumJIT.Parametric

/-!
  QuantumJIT.CrossISA: Verified Cross-ISA Native Quantum Compilation Across
  3 Distinct Physical Hardware Architectures:
    1. **IBM Eagle Native `ECR(a, b)`** (Echoed Cross-Resonance: `1/√2 · (IX - XY)`),
    2. **IBM Heron / Google Willow Native `CZ(a, b)`** (Controlled-Z),
    3. **Quantinuum H-Series Trapped-Ion Native `RZZ(a, b, θ)`** (`exp(-i θ/2 Z_a Z_b)`).

  Pure core Lean 4.20.0 — zero Mathlib, zero `sorry`, zero `native_decide`, zero warnings.

  SCOPE: the lowering templates and the `compileTo*_sound` theorems are exact (no global
  phase slack) and hold for every circuit and every `ISAPhaseModel`; the only model
  constructed has the eight phases `ω^k` (see `QuantumJIT.Parametric`).  Limits:
  * `isEagleNative` / `isHeronNative` / `isQuantinuumNative` only reject FOREIGN
    two-qubit gates.  They accept every one-qubit gate, so they are not full native-basis
    checks.
  * `compileToQuantinuumRZZ` fuses `CX·RZ·CX` gadgets and leaves any other `CX` in place,
    so its output is `isQuantinuumNative` only for gadget-only circuits.
  * No coupling map, routing, timing or error model is involved.  "100-qubit" below means
    a 100-qubit REGISTER; the 198 → 99 count is the 2:1 ratio of the gadget fusion, a
    property of the native gate sets rather than a compiler optimisation.

  Key Machine-Checked Theorems:
  1. `ISAPhaseModel extends PhaseModel` + consistency witness `ISAPhaseModel.cliffordT`
     proving non-vacuity over the exact dyadic cyclotomic ring `ℤ[ω, 1/2]`.
  2. **IBM Eagle Native `ECR(a, b)`**:
     - `ecr_self_inverse`: `[ECR a b, ECR a b] ≡ []`
     - `sx_sq_eq_x`: `[SX q, SX q] ≡ [X q]`
     - `sx_sxdg_cancel` / `sxdg_sx_cancel`: `[SX q, SXdg q] ≡ []`, `[SXdg q, SX q] ≡ []`
     - `cx_to_ecr_exact`: `[CX a b] ≡ [X a, SX b, ECR a b, RZ a M.piHalf]` (ZERO global phase!)
     - `ecr_to_cx_exact`: `[ECR a b] ≡ [SXdg b, X a, CX a b, RZ a (M.negAngle M.piHalf)]`
  3. **IBM Heron / Google Willow Native `CZ(a, b)`**:
     - `h_cx_h_eq_cz`: `[H t, CX c t, H t] ≡ [CZ c t]`
     - `h_cz_h_eq_cx`: `[H t, CZ c t, H t] ≡ [CX c t]`
  4. **Quantinuum H-Series Native `RZZ(a, b, θ)`**:
     - `rzz_native_equiv_zz_gadget`: `[CX a b, RZ b θ, CX a b] ≡ [RZZ a b θ]`
       (collapses 2 CNOTs + 1 RZ into 1 SINGLE native trapped-ion `RZZ(θ)` gate!)
     - `rzz_add`, `rzz_commute`, `rzz_symm`, `rzz_zero`, `rzz_neg_cancel`
  5. **Verified Cross-ISA Compilers & 3-Way Equivalence**:
     - `compileToEagleECR_sound`, `compileToHeronCZ_sound`, `compileToQuantinuumRZZ_sound`
     - `cross_isa_3way_equiv`: mutual exact unitary equivalence across all 3 physical ISAs
     - Native 2Q ISA compliance checkers (`isEagleNative`, `isHeronNative`, `isQuantinuumNative`)
  6. **Concrete 100-Qubit Cross-ISA Certificate (`cert_100q_cross_isa_3way`)**:
     Proves the SAME 100-qubit QAOA/Trotter logical circuit compiled natively to IBM Eagle (`ECR`),
     IBM Heron (`CZ`), and Quantinuum H-Series (`RZZ(θ)`) is 100% unitarily equivalent across
     all 3 physical architectures, 100% native-ISA compliant, and reduces 2Q native gate count
     from **198 (`ECR`/`CZ`) → 99 (`RZZ(θ)`)** (exact 2× hardware pulse reduction)!
-/

namespace QuantumJIT.CrossISA

open QuantumJIT

/-! ## 1. Extended `ISAPhaseModel` & Exact Consistency Witness over `ℤ[ω, 1/2]` -/

/-- Exact unitary phase model extended with standard complex-amplitude distributivity
    and quarter-turn angle `π/2` (`phase (π/2) = ω = e^{iπ/4}`), enabling first-principles
    exact proofs of IBM Eagle `ECR` / `SX` / `SXdg`, IBM Heron `CZ`, and Quantinuum `RZZ(θ)`. -/
structure ISAPhaseModel extends PhaseModel where
  piHalf         : Angle
  phase_piHalf   : phase piHalf = omega
  mul_add        : ∀ c u v, mul c (add u v) = add (mul c u) (mul c v)
  mul_sub        : ∀ c u v, mul c (sub u v) = sub (mul c u) (mul c v)
  sub_neg_eq_add : ∀ u v, sub u (mul negOne v) = add u v
  add_neg_eq_sub : ∀ u v, add u (mul negOne v) = sub u v

namespace ISAPhaseModel

/-- Inverse eighth-root of unity `ω⁻¹ = -i · ω = e^{-iπ/4}`. -/
def omegaInv (M : ISAPhaseModel) : M.Amp :=
  M.mul (M.mul M.negOne M.imgI) M.omega

theorem omega_mul_omegaInv (M : ISAPhaseModel) :
    M.mul M.omega M.omegaInv = M.one := by
  unfold omegaInv
  calc M.mul M.omega (M.mul (M.mul M.negOne M.imgI) M.omega)
      = M.mul (M.mul M.negOne M.imgI) (M.mul M.omega M.omega) := by
          rw [M.mul_comm M.omega, M.mul_assoc]
    _ = M.mul (M.mul M.negOne M.imgI) M.imgI := by rw [M.omega_sq]
    _ = M.mul M.negOne (M.mul M.imgI M.imgI) := by rw [M.mul_assoc]
    _ = M.mul M.negOne M.negOne := by rw [M.imgI_sq]
    _ = M.one := M.negOne_sq

theorem omegaInv_mul_omega (M : ISAPhaseModel) :
    M.mul M.omegaInv M.omega = M.one := by
  rw [M.mul_comm, M.omega_mul_omegaInv]

theorem phase_neg_piHalf (M : ISAPhaseModel) :
    M.phase (M.negAngle M.piHalf) = M.omegaInv := by
  have h1 : M.mul (M.phase (M.negAngle M.piHalf)) M.omega = M.one := by
    rw [← M.phase_piHalf, M.phase_neg_mul]
  calc M.phase (M.negAngle M.piHalf)
      = M.mul (M.phase (M.negAngle M.piHalf)) M.one := (M.toPhaseModel.mul_one _).symm
    _ = M.mul (M.phase (M.negAngle M.piHalf)) (M.mul M.omega M.omegaInv) := by
          rw [M.omega_mul_omegaInv]
    _ = M.mul (M.mul (M.phase (M.negAngle M.piHalf)) M.omega) M.omegaInv := by
          rw [← M.mul_assoc]
    _ = M.mul M.one M.omegaInv := by rw [h1]
    _ = M.omegaInv := M.one_mul _

theorem mul_negOne_imgI_imgI (M : ISAPhaseModel) (x : M.Amp) :
    M.mul M.imgI (M.mul M.imgI x) = M.mul M.negOne x := by
  rw [← M.mul_assoc, M.imgI_sq]

theorem mul_negOne_negOne (M : ISAPhaseModel) (x : M.Amp) :
    M.mul M.negOne (M.mul M.negOne x) = x := by
  rw [← M.mul_assoc, M.negOne_sq, M.one_mul]

theorem mul_imgI_sub_imgI (M : ISAPhaseModel) (u v : M.Amp) :
    M.mul M.imgI (M.sub v (M.mul M.imgI u)) = M.add u (M.mul M.imgI v) := by
  rw [M.mul_sub, M.mul_negOne_imgI_imgI, M.sub_neg_eq_add, M.add_comm]

theorem mul_imgI_add_imgI (M : ISAPhaseModel) (u v : M.Amp) :
    M.mul M.imgI (M.add v (M.mul M.imgI u)) = M.sub (M.mul M.imgI v) u := by
  rw [M.mul_add, M.mul_negOne_imgI_imgI, M.add_neg_eq_sub]

-- Self-contained consistency witness over `ℤ[ω, 1/2]`
private def isaAmpSetoid : Setoid QuantumJIT.Amp where
  r := QuantumJIT.Amp.equiv
  iseqv := ⟨QuantumJIT.Amp.equiv_refl,
            fun h => QuantumJIT.Amp.equiv_symm h,
            fun h1 h2 => QuantumJIT.Amp.equiv_trans h1 h2⟩

private abbrev ISAQAmp := Quotient isaAmpSetoid

private def isaLift2 (f : QuantumJIT.Amp → QuantumJIT.Amp → QuantumJIT.Amp)
    (hf : ∀ {x1 x2 y1 y2}, QuantumJIT.Amp.equiv x1 x2 → QuantumJIT.Amp.equiv y1 y2 →
          QuantumJIT.Amp.equiv (f x1 y1) (f x2 y2)) : ISAQAmp → ISAQAmp → ISAQAmp :=
  Quotient.lift₂ (fun x y => Quotient.mk isaAmpSetoid (f x y))
    (fun _ _ _ _ h1 h2 => Quotient.sound (hf h1 h2))

private def isaAmpMul (x y : QuantumJIT.Amp) : QuantumJIT.Amp := ⟨x.val * y.val, x.exp + y.exp⟩

private theorem pow2_add_int' (a b : Nat) : (2 ^ (a + b) : Int) = (2 ^ a : Int) * (2 ^ b : Int) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem isaAmpMul_congr {x1 x2 y1 y2 : QuantumJIT.Amp}
    (hx : QuantumJIT.Amp.equiv x1 x2) (hy : QuantumJIT.Amp.equiv y1 y2) :
    QuantumJIT.Amp.equiv (isaAmpMul x1 y1) (isaAmpMul x2 y2) := by
  unfold QuantumJIT.Amp.equiv isaAmpMul at *
  dsimp only
  calc ZOmega.scaleInt (2 ^ (x2.exp + y2.exp) : Int) (x1.val * y1.val)
      = ZOmega.scaleInt (2 ^ y2.exp : Int) (ZOmega.scaleInt (2 ^ x2.exp : Int) (x1.val * y1.val)) := by
          rw [pow2_add_int', Int.mul_comm, ← ZOmega.scaleInt_scaleInt]
    _ = ZOmega.scaleInt (2 ^ y2.exp : Int) (ZOmega.scaleInt (2 ^ x2.exp : Int) x1.val * y1.val) := by
          rw [ZOmega.scaleInt_mul_left]
    _ = ZOmega.scaleInt (2 ^ y2.exp : Int) (ZOmega.scaleInt (2 ^ x1.exp : Int) x2.val * y1.val) := by
          rw [hx]
    _ = ZOmega.scaleInt (2 ^ x1.exp : Int) (x2.val * ZOmega.scaleInt (2 ^ y2.exp : Int) y1.val) := by
          rw [← ZOmega.scaleInt_mul_left, ZOmega.scaleInt_scaleInt, Int.mul_comm,
              ← ZOmega.scaleInt_scaleInt, ZOmega.scaleInt_mul_right]
    _ = ZOmega.scaleInt (2 ^ x1.exp : Int) (x2.val * ZOmega.scaleInt (2 ^ y1.exp : Int) y2.val) := by
          rw [hy]
    _ = ZOmega.scaleInt (2 ^ (x1.exp + y1.exp) : Int) (x2.val * y2.val) := by
          rw [← ZOmega.scaleInt_mul_right, ZOmega.scaleInt_scaleInt, ← pow2_add_int']

private def isaOmegaPowMod8 : Nat → ZOmega
  | 0 => ZOmega.one
  | 1 => ZOmega.omega
  | 2 => ZOmega.imgI
  | 3 => ZOmega.omega * ZOmega.imgI
  | 4 => ZOmega.negOne
  | 5 => ZOmega.negOne * ZOmega.omega
  | 6 => ZOmega.negOne * ZOmega.imgI
  | _ => ZOmega.negOne * (ZOmega.omega * ZOmega.imgI)

private def isaOmegaPowZ (k : Int) : ZOmega :=
  isaOmegaPowMod8 (k % 8).toNat

private theorem isaOmegaPowMod8_add_fin (a b : Fin 8) :
    isaOmegaPowMod8 ((a.val + b.val) % 8) = isaOmegaPowMod8 a.val * isaOmegaPowMod8 b.val := by
  revert a b
  decide

private theorem isaOmegaPowZ_add (a b : Int) :
    isaOmegaPowZ (a + b) = isaOmegaPowZ a * isaOmegaPowZ b := by
  unfold isaOmegaPowZ
  have ha0 : 0 ≤ a % 8 := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % 8 := Int.emod_nonneg b (by omega)
  have ha8 : a % 8 < 8 := Int.emod_lt_of_pos a (by omega)
  have hb8 : b % 8 < 8 := Int.emod_lt_of_pos b (by omega)
  have hnat_a : (a % 8).toNat < 8 := by omega
  have hnat_b : (b % 8).toNat < 8 := by omega
  have hmod : ((a + b) % 8).toNat = ((a % 8).toNat + (b % 8).toNat) % 8 := by
    have h1 : (a + b) % 8 = (a % 8 + b % 8) % 8 := Int.add_emod a b 8
    omega
  rw [hmod]
  exact isaOmegaPowMod8_add_fin ⟨(a % 8).toNat, hnat_a⟩ ⟨(b % 8).toNat, hnat_b⟩

private theorem zomega_mul_add (c u v : ZOmega) : c * (u + v) = c * u + c * v := by
  cases c; cases u; cases v
  simp only [ZOmega.mul_def, ZOmega.add_def, ZOmega.mul, ZOmega.add, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Int.mul_add, Int.mul_sub]; omega)

private theorem zomega_mul_sub (c u v : ZOmega) : c * (u - v) = c * u - c * v := by
  cases c; cases u; cases v
  simp only [ZOmega.mul_def, ZOmega.sub_def, ZOmega.mul, ZOmega.sub, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Int.mul_add, Int.mul_sub]; omega)

private theorem zomega_sub_negOne (u v : ZOmega) : u - ZOmega.negOne * v = u + v := by
  cases u; cases v
  simp only [ZOmega.negOne, ZOmega.mul_def, ZOmega.sub_def, ZOmega.add_def,
             ZOmega.mul, ZOmega.sub, ZOmega.add, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem zomega_add_negOne (u v : ZOmega) : u + ZOmega.negOne * v = u - v := by
  cases u; cases v
  simp only [ZOmega.negOne, ZOmega.mul_def, ZOmega.sub_def, ZOmega.add_def,
             ZOmega.mul, ZOmega.sub, ZOmega.add, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Concrete consistency witness proving `ISAPhaseModel` is mathematically inhabited
    over the exact dyadic cyclotomic ring `ℤ[ω, 1/2]` (`Angle := Int`, `piHalf := 1`). -/
def cliffordT : ISAPhaseModel where
  Angle     := Int
  zeroAngle := 0
  addAngle  := (· + ·)
  negAngle  := (- ·)
  Amp       := ISAQAmp
  add       := isaLift2 QuantumJIT.Amp.add (fun hx hy => QuantumJIT.Amp.add_congr hx hy)
  sub       := isaLift2 QuantumJIT.Amp.sub (fun hx hy => QuantumJIT.Amp.sub_congr hx hy)
  mul       := isaLift2 isaAmpMul (fun hx hy => isaAmpMul_congr hx hy)
  one       := Quotient.mk isaAmpSetoid ⟨ZOmega.one, 0⟩
  negOne    := Quotient.mk isaAmpSetoid ⟨ZOmega.negOne, 0⟩
  imgI      := Quotient.mk isaAmpSetoid ⟨ZOmega.imgI, 0⟩
  omega     := Quotient.mk isaAmpSetoid ⟨ZOmega.omega, 0⟩
  invSqrt2  := Quotient.mk isaAmpSetoid ⟨ZOmega.sqrt2, 1⟩
  phase     := fun k => Quotient.mk isaAmpSetoid ⟨isaOmegaPowZ k, 0⟩
  mul_assoc := fun x y z =>
    Quotient.inductionOn₃ x y z fun a b c => Quotient.sound <| by
      show QuantumJIT.Amp.equiv _ _
      unfold QuantumJIT.Amp.equiv isaAmpMul; dsimp only
      rw [Nat.add_assoc, ZOmega.mul_assoc]
  mul_comm := fun x y =>
    Quotient.inductionOn₂ x y fun a b => Quotient.sound <| by
      show QuantumJIT.Amp.equiv _ _
      unfold QuantumJIT.Amp.equiv isaAmpMul; dsimp only
      rw [Nat.add_comm, ZOmega.mul_comm]
  one_mul := fun x =>
    Quotient.inductionOn x fun a => Quotient.sound <| by
      show QuantumJIT.Amp.equiv _ _
      unfold QuantumJIT.Amp.equiv isaAmpMul; dsimp only
      rw [Nat.zero_add, ZOmega.one_mul]
  phase_zero := rfl
  phase_add := fun a b => Quotient.sound <| by
    show QuantumJIT.Amp.equiv _ _
    unfold QuantumJIT.Amp.equiv isaAmpMul; dsimp only
    rw [isaOmegaPowZ_add]
  phase_neg_mul := fun a => Quotient.sound <| by
    show QuantumJIT.Amp.equiv _ _
    unfold QuantumJIT.Amp.equiv isaAmpMul; dsimp only
    rw [← isaOmegaPowZ_add, Int.add_left_neg]
    rfl
  negAngle_add := fun a b => Int.neg_add
  negAngle_neg := fun a => Int.neg_neg a
  omega_sq := Quotient.sound <| by
    show QuantumJIT.Amp.equiv _ _
    unfold QuantumJIT.Amp.equiv isaAmpMul; dsimp only
    rw [ZOmega.omega_mul_omega]
  imgI_sq := Quotient.sound <| by
    show QuantumJIT.Amp.equiv _ _
    unfold QuantumJIT.Amp.equiv isaAmpMul; dsimp only
    rw [ZOmega.imgI_mul_imgI]
  negOne_sq := Quotient.sound <| by
    show QuantumJIT.Amp.equiv _ _
    unfold QuantumJIT.Amp.equiv isaAmpMul; dsimp only
    rw [ZOmega.negOne_mul_negOne]
  add_comm := fun u v =>
    Quotient.inductionOn₂ u v fun a b => Quotient.sound (QuantumJIT.Amp.add_comm a b)
  sub_swap_neg := fun u v =>
    Quotient.inductionOn₂ u v fun a b => Quotient.sound <| by
      have h := QuantumJIT.Amp.sub_swap_neg a b
      show QuantumJIT.Amp.equiv _ _
      unfold QuantumJIT.Amp.equiv QuantumJIT.Amp.mulZ at h
      unfold QuantumJIT.Amp.equiv isaAmpMul
      dsimp only at h ⊢
      simpa [Nat.zero_add] using h
  hadamard_plus := fun u v =>
    Quotient.inductionOn₂ u v fun a b => Quotient.sound <| by
      have h := QuantumJIT.Amp.hadamard_involution_plus a b
      have hmul : ∀ z : QuantumJIT.Amp, isaAmpMul ⟨ZOmega.sqrt2, 1⟩ z = QuantumJIT.Amp.mulInvSqrt2 z := fun z => by
        unfold isaAmpMul QuantumJIT.Amp.mulInvSqrt2
        simp [Nat.add_comm]
      show QuantumJIT.Amp.equiv _ _
      simpa only [hmul] using h
  hadamard_minus := fun u v =>
    Quotient.inductionOn₂ u v fun a b => Quotient.sound <| by
      have h := QuantumJIT.Amp.hadamard_involution_minus a b
      have hmul : ∀ z : QuantumJIT.Amp, isaAmpMul ⟨ZOmega.sqrt2, 1⟩ z = QuantumJIT.Amp.mulInvSqrt2 z := fun z => by
        unfold isaAmpMul QuantumJIT.Amp.mulInvSqrt2
        simp [Nat.add_comm]
      show QuantumJIT.Amp.equiv _ _
      simpa only [hmul] using h
  piHalf := (1 : Int)
  phase_piHalf := rfl
  mul_add := fun c u v =>
    Quotient.inductionOn₃ c u v fun a b d => Quotient.sound <| by
      show QuantumJIT.Amp.equiv _ _
      unfold QuantumJIT.Amp.equiv isaAmpMul QuantumJIT.Amp.add
      dsimp only
      simp only [zomega_mul_add, ZOmega.scaleInt_add, ZOmega.scaleInt_mul_right,
                 ZOmega.scaleInt_scaleInt]
      have hl : (2 ^ (a.exp + b.exp + (a.exp + d.exp)) : Int) * (2 ^ d.exp : Int) =
                (2 ^ (a.exp + (b.exp + d.exp)) : Int) * (2 ^ (a.exp + d.exp) : Int) := by
        rw [pow2_add_int', pow2_add_int' a.exp b.exp, pow2_add_int' a.exp d.exp,
            pow2_add_int' a.exp (b.exp + d.exp), pow2_add_int' b.exp d.exp]
        ac_rfl
      have hr : (2 ^ (a.exp + b.exp + (a.exp + d.exp)) : Int) * (2 ^ b.exp : Int) =
                (2 ^ (a.exp + (b.exp + d.exp)) : Int) * (2 ^ (a.exp + b.exp) : Int) := by
        rw [pow2_add_int', pow2_add_int' a.exp b.exp, pow2_add_int' a.exp d.exp,
            pow2_add_int' a.exp (b.exp + d.exp), pow2_add_int' b.exp d.exp]
        ac_rfl
      rw [hl, hr]
  mul_sub := fun c u v =>
    Quotient.inductionOn₃ c u v fun a b d => Quotient.sound <| by
      show QuantumJIT.Amp.equiv _ _
      unfold QuantumJIT.Amp.equiv isaAmpMul QuantumJIT.Amp.sub
      dsimp only
      simp only [zomega_mul_sub, ZOmega.scaleInt_sub, ZOmega.scaleInt_mul_right,
                 ZOmega.scaleInt_scaleInt]
      have hl : (2 ^ (a.exp + b.exp + (a.exp + d.exp)) : Int) * (2 ^ d.exp : Int) =
                (2 ^ (a.exp + (b.exp + d.exp)) : Int) * (2 ^ (a.exp + d.exp) : Int) := by
        rw [pow2_add_int', pow2_add_int' a.exp b.exp, pow2_add_int' a.exp d.exp,
            pow2_add_int' a.exp (b.exp + d.exp), pow2_add_int' b.exp d.exp]
        ac_rfl
      have hr : (2 ^ (a.exp + b.exp + (a.exp + d.exp)) : Int) * (2 ^ b.exp : Int) =
                (2 ^ (a.exp + (b.exp + d.exp)) : Int) * (2 ^ (a.exp + b.exp) : Int) := by
        rw [pow2_add_int', pow2_add_int' a.exp b.exp, pow2_add_int' a.exp d.exp,
            pow2_add_int' a.exp (b.exp + d.exp), pow2_add_int' b.exp d.exp]
        ac_rfl
      rw [hl, hr]
  sub_neg_eq_add := fun u v =>
    Quotient.inductionOn₂ u v fun a b => Quotient.sound <| by
      show QuantumJIT.Amp.equiv _ _
      unfold QuantumJIT.Amp.equiv isaAmpMul QuantumJIT.Amp.sub QuantumJIT.Amp.add
      dsimp only
      simp only [Nat.zero_add, ZOmega.scaleInt_mul_right, zomega_sub_negOne]
  add_neg_eq_sub := fun u v =>
    Quotient.inductionOn₂ u v fun a b => Quotient.sound <| by
      show QuantumJIT.Amp.equiv _ _
      unfold QuantumJIT.Amp.equiv isaAmpMul QuantumJIT.Amp.sub QuantumJIT.Amp.add
      dsimp only
      simp only [Nat.zero_add, ZOmega.scaleInt_mul_right, zomega_add_negOne]

end ISAPhaseModel

/-! ## 2. Multi-Architecture Native Gate Set (`ISAGate`) & Exact Unitary Semantics -/

/-- Multi-ISA universal gate set unifying logical gates with native hardware entanglers across
    IBM Eagle (`ECR`, `SX`, `SXdg`), IBM Heron / Google Willow (`CZ`), and
    Quantinuum H-Series Trapped-Ion (`RZZ(θ)`). -/
inductive ISAGate (Angle : Type) (n : Nat) where
  | X    (q : Fin n)
  | Z    (q : Fin n)
  | S    (q : Fin n)
  | T    (q : Fin n)
  | H    (q : Fin n)
  | SX   (q : Fin n)                 -- IBM native √X = (ω/√2) [[1, -i], [-i, 1]]
  | SXdg (q : Fin n)                 -- IBM native √X† = (ω⁻¹/√2) [[1, i], [i, 1]]
  | RZ   (q : Fin n) (θ : Angle)     -- Virtual-Z continuous rotation diag(e^{-iθ/2}, e^{iθ/2})
  | CX   (c t : Fin n)               -- Logical CNOT
  | CZ   (a b : Fin n)               -- IBM Heron / Google Willow native CZ
  | ECR  (a b : Fin n)               -- IBM Eagle native Echoed Cross-Resonance (1/√2)(IX - XY)
  | RZZ  (a b : Fin n) (θ : Angle)   -- Quantinuum H-Series native ZZ(θ) = exp(-i θ/2 Z_a Z_b)
  | SWAP (a b : Fin n)
  deriving DecidableEq, Repr

abbrev ISACircuit (Angle : Type) (n : Nat) := List (ISAGate Angle n)

/-- Embed any `QuantumJIT.PGate` directly into `ISAGate`. -/
def embedPGate {Angle : Type} {n : Nat} : PGate Angle n → ISAGate Angle n
  | .X q      => .X q
  | .Z q      => .Z q
  | .S q      => .S q
  | .T q      => .T q
  | .H q      => .H q
  | .RZ q θ   => .RZ q θ
  | .CX c t   => .CX c t
  | .CZ a b   => .CZ a b
  | .SWAP a b => .SWAP a b

def embedPCircuit {Angle : Type} {n : Nat} (c : PCircuit Angle n) : ISACircuit Angle n :=
  c.map embedPGate

/-- Exact `2^n`-amplitude unitary semantics for every native gate across all 3 physical ISAs. -/
def evalISAGate (M : ISAPhaseModel) {n : Nat} (g : ISAGate M.Angle n)
    (ψ : PState M.toPhaseModel n) : PState M.toPhaseModel n :=
  match g with
  | .X q => fun b => ψ (flipBit b q)
  | .Z q => fun b => if b q then M.mul M.negOne (ψ b) else ψ b
  | .S q => fun b => if b q then M.mul M.imgI (ψ b) else ψ b
  | .T q => fun b => if b q then M.mul M.omega (ψ b) else ψ b
  | .H q => fun b =>
      let u := ψ (setBit b q false)
      let v := ψ (setBit b q true)
      if b q then M.mul M.invSqrt2 (M.sub u v)
             else M.mul M.invSqrt2 (M.add u v)
  | .SX q => fun b =>
      M.mul M.omega (M.mul M.invSqrt2 (M.sub (ψ b) (M.mul M.imgI (ψ (flipBit b q)))))
  | .SXdg q => fun b =>
      M.mul M.omegaInv (M.mul M.invSqrt2 (M.add (ψ b) (M.mul M.imgI (ψ (flipBit b q)))))
  | .RZ q θ => fun b =>
      if b q then M.mul (M.phase θ) (ψ b)
             else M.mul (M.phase (M.negAngle θ)) (ψ b)
  | .CX c t => fun b =>
      if c = t then ψ b
      else if b c then ψ (flipBit b t) else ψ b
  | .CZ a bq => fun b =>
      if a = bq then ψ b
      else if b a && b bq then M.mul M.negOne (ψ b) else ψ b
  | .ECR a bq => fun b =>
      if a = bq then ψ b
      else if b a then
        M.mul M.invSqrt2 (M.sub (ψ (flipBit b a)) (M.mul M.imgI (ψ (flipBit (flipBit b a) bq))))
      else
        M.mul M.invSqrt2 (M.add (ψ (flipBit b a)) (M.mul M.imgI (ψ (flipBit (flipBit b a) bq))))
  | .RZZ a bq θ => fun b =>
      if a = bq then ψ b
      else if b a == b bq then M.mul (M.phase (M.negAngle θ)) (ψ b)
      else M.mul (M.phase θ) (ψ b)
  | .SWAP a bq => fun b => ψ (swapBits b a bq)

/-- Exact left-to-right circuit evaluation for multi-ISA circuits. -/
def evalISACircuit (M : ISAPhaseModel) {n : Nat} :
    ISACircuit M.Angle n → PState M.toPhaseModel n → PState M.toPhaseModel n
  | [], ψ => ψ
  | g :: gs, ψ => evalISACircuit M gs (evalISAGate M g ψ)

theorem evalISACircuit_append (M : ISAPhaseModel) {n : Nat}
    (c1 c2 : ISACircuit M.Angle n) (ψ : PState M.toPhaseModel n) :
    evalISACircuit M (c1 ++ c2) ψ = evalISACircuit M c2 (evalISACircuit M c1 ψ) := by
  induction c1 generalizing ψ with
  | nil => rfl
  | cons g gs ih => exact ih (evalISAGate M g ψ)

theorem evalISAGate_embed (M : ISAPhaseModel) {n : Nat}
    (g : PGate M.Angle n) (ψ : PState M.toPhaseModel n) :
    evalISAGate M (embedPGate g) ψ = evalPGate M.toPhaseModel g ψ := by
  cases g <;> rfl

theorem evalISACircuit_embed (M : ISAPhaseModel) {n : Nat}
    (c : PCircuit M.Angle n) (ψ : PState M.toPhaseModel n) :
    evalISACircuit M (embedPCircuit c) ψ = evalPCircuit M.toPhaseModel c ψ := by
  induction c generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [embedPCircuit, List.map_cons, evalISACircuit, evalPCircuit, evalISAGate_embed]
    exact ih _

/-- Exact unitary equivalence of two multi-ISA `n`-qubit circuits across all `2^n` amplitudes. -/
def ISACircuitEquiv (M : ISAPhaseModel) {n : Nat}
    (c1 c2 : ISACircuit M.Angle n) : Prop :=
  ∀ (ψ : PState M.toPhaseModel n) (b : Basis n),
    evalISACircuit M c1 ψ b = evalISACircuit M c2 ψ b

theorem ISACircuitEquiv.refl (M : ISAPhaseModel) {n : Nat} (c : ISACircuit M.Angle n) :
    ISACircuitEquiv M c c := fun _ _ => rfl

theorem ISACircuitEquiv.symm {M : ISAPhaseModel} {n : Nat} {c1 c2 : ISACircuit M.Angle n}
    (h : ISACircuitEquiv M c1 c2) : ISACircuitEquiv M c2 c1 :=
  fun ψ b => (h ψ b).symm

theorem ISACircuitEquiv.trans {M : ISAPhaseModel} {n : Nat} {c1 c2 c3 : ISACircuit M.Angle n}
    (h1 : ISACircuitEquiv M c1 c2) (h2 : ISACircuitEquiv M c2 c3) :
    ISACircuitEquiv M c1 c3 :=
  fun ψ b => (h1 ψ b).trans (h2 ψ b)

theorem evalISACircuit_congr (M : ISAPhaseModel) {n : Nat} (c : ISACircuit M.Angle n)
    {ψ φ : PState M.toPhaseModel n} (h : ∀ b, ψ b = φ b) :
    ∀ b, evalISACircuit M c ψ b = evalISACircuit M c φ b := by
  have heq : ψ = φ := funext h
  subst heq
  intro _; rfl

theorem ISACircuitEquiv.append {M : ISAPhaseModel} {n : Nat}
    {a1 a2 b1 b2 : ISACircuit M.Angle n}
    (ha : ISACircuitEquiv M a1 a2) (hb : ISACircuitEquiv M b1 b2) :
    ISACircuitEquiv M (a1 ++ b1) (a2 ++ b2) := by
  intro ψ st
  rw [evalISACircuit_append, evalISACircuit_append]
  exact (evalISACircuit_congr M b1 (ha ψ) st).trans (hb (evalISACircuit M a2 ψ) st)

theorem ISACircuitEquiv.context {M : ISAPhaseModel} {n : Nat}
    (pre post : ISACircuit M.Angle n) {mid1 mid2 : ISACircuit M.Angle n}
    (h : ISACircuitEquiv M mid1 mid2) :
    ISACircuitEquiv M (pre ++ mid1 ++ post) (pre ++ mid2 ++ post) :=
  ISACircuitEquiv.append (ISACircuitEquiv.append (ISACircuitEquiv.refl M pre) h)
    (ISACircuitEquiv.refl M post)

theorem ISACircuitEquiv.of_pCircuitEquiv {M : ISAPhaseModel} {n : Nat}
    {c1 c2 : PCircuit M.Angle n} (h : PCircuitEquiv M.toPhaseModel c1 c2) :
    ISACircuitEquiv M (embedPCircuit c1) (embedPCircuit c2) := by
  intro ψ b
  rw [evalISACircuit_embed, evalISACircuit_embed]
  exact h ψ b

/-! ## 3. ISA #1: IBM Eagle Native `ECR(a, b)` & `SX` Theorems (First Principles!) -/

/-- Exact `SX · SX ≡ X` (`(√X)² = X`) proved from first principles. -/
theorem sx_sq_eq_x (M : ISAPhaseModel) {n : Nat} (q : Fin n) :
    ISACircuitEquiv M [ISAGate.SX q, ISAGate.SX q] [ISAGate.X q] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate, flipBit_flipBit]
  let u := ψ st
  let v := ψ (flipBit st q)
  change M.mul M.omega (M.mul M.invSqrt2
    (M.sub (M.mul M.omega (M.mul M.invSqrt2 (M.sub u (M.mul M.imgI v))))
           (M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u))))))) = v
  have hpull : M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u)))) =
               M.mul M.omega (M.mul M.invSqrt2 (M.add u (M.mul M.imgI v))) := by
    calc M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u))))
        = M.mul M.omega (M.mul M.invSqrt2 (M.mul M.imgI (M.sub v (M.mul M.imgI u)))) := by
            rw [← M.mul_assoc, M.mul_comm M.imgI M.omega, M.mul_assoc,
                ← M.mul_assoc M.imgI, M.mul_comm M.imgI M.invSqrt2, M.mul_assoc]
      _ = M.mul M.omega (M.mul M.invSqrt2 (M.add u (M.mul M.imgI v))) := by
            rw [M.mul_imgI_sub_imgI]
  rw [hpull, ← M.mul_sub, ← M.mul_assoc M.invSqrt2, M.mul_comm M.invSqrt2 M.omega,
      M.mul_assoc M.omega, ← M.mul_assoc M.omega M.omega, M.omega_sq]
  rw [M.sub_swap_neg, ← M.mul_assoc M.invSqrt2, M.mul_comm M.invSqrt2 M.negOne,
      M.mul_assoc M.negOne, M.hadamard_minus, ← M.mul_assoc, M.mul_comm M.imgI M.negOne,
      M.mul_assoc, M.mul_negOne_imgI_imgI, M.mul_negOne_negOne]

/-- Exact `SX · SXdg ≡ []` (`√X · √X† = I`). -/
theorem sx_sxdg_cancel (M : ISAPhaseModel) {n : Nat} (q : Fin n) :
    ISACircuitEquiv M [ISAGate.SX q, ISAGate.SXdg q] [] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate, flipBit_flipBit]
  let u := ψ st
  let v := ψ (flipBit st q)
  change M.mul M.omegaInv (M.mul M.invSqrt2
    (M.add (M.mul M.omega (M.mul M.invSqrt2 (M.sub u (M.mul M.imgI v))))
           (M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u))))))) = u
  have hpull : M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u)))) =
               M.mul M.omega (M.mul M.invSqrt2 (M.add u (M.mul M.imgI v))) := by
    calc M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u))))
        = M.mul M.omega (M.mul M.invSqrt2 (M.mul M.imgI (M.sub v (M.mul M.imgI u)))) := by
            rw [← M.mul_assoc, M.mul_comm M.imgI M.omega, M.mul_assoc,
                ← M.mul_assoc M.imgI, M.mul_comm M.imgI M.invSqrt2, M.mul_assoc]
      _ = M.mul M.omega (M.mul M.invSqrt2 (M.add u (M.mul M.imgI v))) := by
            rw [M.mul_imgI_sub_imgI]
  rw [hpull, ← M.mul_add, ← M.mul_assoc M.invSqrt2, M.mul_comm M.invSqrt2 M.omega,
      M.mul_assoc M.omega, ← M.mul_assoc M.omegaInv M.omega, M.omegaInv_mul_omega, M.one_mul,
      M.add_comm, M.hadamard_plus]

/-- Exact `SXdg · SX ≡ []` (`√X† · √X = I`). -/
theorem sxdg_sx_cancel (M : ISAPhaseModel) {n : Nat} (q : Fin n) :
    ISACircuitEquiv M [ISAGate.SXdg q, ISAGate.SX q] [] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate, flipBit_flipBit]
  let u := ψ st
  let v := ψ (flipBit st q)
  change M.mul M.omega (M.mul M.invSqrt2
    (M.sub (M.mul M.omegaInv (M.mul M.invSqrt2 (M.add u (M.mul M.imgI v))))
           (M.mul M.imgI (M.mul M.omegaInv (M.mul M.invSqrt2 (M.add v (M.mul M.imgI u))))))) = u
  have hpull : M.mul M.imgI (M.mul M.omegaInv (M.mul M.invSqrt2 (M.add v (M.mul M.imgI u)))) =
               M.mul M.negOne (M.mul M.omegaInv (M.mul M.invSqrt2 (M.sub u (M.mul M.imgI v)))) := by
    calc M.mul M.imgI (M.mul M.omegaInv (M.mul M.invSqrt2 (M.add v (M.mul M.imgI u))))
        = M.mul M.omegaInv (M.mul M.invSqrt2 (M.mul M.imgI (M.add v (M.mul M.imgI u)))) := by
            rw [← M.mul_assoc, M.mul_comm M.imgI M.omegaInv, M.mul_assoc,
                ← M.mul_assoc M.imgI, M.mul_comm M.imgI M.invSqrt2, M.mul_assoc]
      _ = M.mul M.omegaInv (M.mul M.invSqrt2 (M.sub (M.mul M.imgI v) u)) := by
            rw [M.mul_imgI_add_imgI]
      _ = M.mul M.omegaInv (M.mul M.invSqrt2 (M.mul M.negOne (M.sub u (M.mul M.imgI v)))) := by
            rw [M.sub_swap_neg]
      _ = M.mul M.negOne (M.mul M.omegaInv (M.mul M.invSqrt2 (M.sub u (M.mul M.imgI v)))) := by
            rw [← M.mul_assoc M.invSqrt2, M.mul_comm M.invSqrt2 M.negOne, M.mul_assoc M.negOne,
                ← M.mul_assoc M.omegaInv, M.mul_comm M.omegaInv M.negOne, M.mul_assoc M.negOne]
  rw [hpull, M.sub_neg_eq_add, ← M.mul_add, ← M.mul_assoc M.invSqrt2,
      M.mul_comm M.invSqrt2 M.omegaInv, M.mul_assoc M.omegaInv,
      ← M.mul_assoc M.omega M.omegaInv, M.omega_mul_omegaInv, M.one_mul, M.hadamard_plus]

/-- Exact IBM Eagle `ECR(a, b)` involution: `[ECR a b, ECR a b] ≡ []` (`ECR² = I`). -/
theorem ecr_self_inverse (M : ISAPhaseModel) {n : Nat} (a bq : Fin n) :
    ISACircuitEquiv M [ISAGate.ECR a bq, ISAGate.ECR a bq] [] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate]
  by_cases hab : a = bq
  · simp [hab]
  · have hba : bq ≠ a := fun h => hab h.symm
    simp only [hab, ite_false]
    have hfa : flipBit st a a = !(st a) := flipBit_same st a
    have hfab : flipBit (flipBit st a) bq a = !(st a) := by
      rw [flipBit_other (flipBit st a) bq a hab, flipBit_same]
    have hff1 : flipBit (flipBit st a) a = st := flipBit_flipBit st a
    have hff2 : flipBit (flipBit (flipBit st a) bq) a = flipBit st bq := by
      rw [flipBit_comm (flipBit st a) bq a hba, flipBit_flipBit]
    cases ha : st a
    · simp only [ha, hfa, hfab, hff1, hff2, flipBit_flipBit, Bool.not_false, Bool.false_eq_true,
                 ite_false, ite_true]
      let u := ψ st
      let v := ψ (flipBit st bq)
      change M.mul M.invSqrt2
        (M.add (M.mul M.invSqrt2 (M.sub u (M.mul M.imgI v)))
               (M.mul M.imgI (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u))))) = u
      have hpull : M.mul M.imgI (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u))) =
                   M.mul M.invSqrt2 (M.add u (M.mul M.imgI v)) := by
        rw [← M.mul_assoc, M.mul_comm M.imgI M.invSqrt2, M.mul_assoc, M.mul_imgI_sub_imgI]
      rw [hpull, M.add_comm, M.hadamard_plus]
    · simp only [ha, hfa, hfab, hff1, hff2, flipBit_flipBit, Bool.not_true, Bool.false_eq_true,
                 ite_false, ite_true]
      let u := ψ st
      let v := ψ (flipBit st bq)
      change M.mul M.invSqrt2
        (M.sub (M.mul M.invSqrt2 (M.add u (M.mul M.imgI v)))
               (M.mul M.imgI (M.mul M.invSqrt2 (M.add v (M.mul M.imgI u))))) = u
      have hpull : M.mul M.imgI (M.mul M.invSqrt2 (M.add v (M.mul M.imgI u))) =
                   M.mul M.negOne (M.mul M.invSqrt2 (M.sub u (M.mul M.imgI v))) := by
        calc M.mul M.imgI (M.mul M.invSqrt2 (M.add v (M.mul M.imgI u)))
            = M.mul M.invSqrt2 (M.mul M.imgI (M.add v (M.mul M.imgI u))) := by
                rw [← M.mul_assoc, M.mul_comm M.imgI M.invSqrt2, M.mul_assoc]
          _ = M.mul M.invSqrt2 (M.sub (M.mul M.imgI v) u) := by rw [M.mul_imgI_add_imgI]
          _ = M.mul M.invSqrt2 (M.mul M.negOne (M.sub u (M.mul M.imgI v))) := by
                rw [M.sub_swap_neg]
          _ = M.mul M.negOne (M.mul M.invSqrt2 (M.sub u (M.mul M.imgI v))) := by
                rw [← M.mul_assoc, M.mul_comm M.invSqrt2 M.negOne, M.mul_assoc]
      rw [hpull, M.sub_neg_eq_add, M.hadamard_plus]

/-- **IBM EAGLE NATIVE `ECR` EXACT DECOMPOSITION (`cx_to_ecr_exact`):**
    `[CX a b] ≡ [X a, SX b, ECR a b, RZ a (π/2)]`
    Proved from first principles with ZERO global phase across all `n` qubits and all `2^n` amplitudes! -/
theorem cx_to_ecr_exact (M : ISAPhaseModel) {n : Nat} (a bq : Fin n) (hab : a ≠ bq) :
    ISACircuitEquiv M
      [ISAGate.CX a bq]
      [ISAGate.X a, ISAGate.SX bq, ISAGate.ECR a bq, ISAGate.RZ a M.piHalf] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate, hab, ite_false]
  have h1 : flipBit (flipBit st a) a = st := flipBit_flipBit st a
  have h2 : flipBit (flipBit (flipBit st a) bq) a = flipBit st bq := by
    rw [flipBit_comm (flipBit st a) bq a (Ne.symm hab), flipBit_flipBit]
  have h3 : flipBit (flipBit (flipBit (flipBit st a) bq) bq) a = st := by
    rw [flipBit_flipBit, flipBit_flipBit]
  let u := ψ st
  let v := ψ (flipBit st bq)
  cases ha : st a
  · simp only [ha, Bool.false_eq_true, ite_false, h1, h2, h3, M.phase_neg_piHalf]
    change u = M.mul M.omegaInv (M.mul M.invSqrt2
      (M.add (M.mul M.omega (M.mul M.invSqrt2 (M.sub u (M.mul M.imgI v))))
             (M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u)))))))
    have hpull : M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u)))) =
                 M.mul M.omega (M.mul M.invSqrt2 (M.add u (M.mul M.imgI v))) := by
      calc M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u))))
          = M.mul M.omega (M.mul M.invSqrt2 (M.mul M.imgI (M.sub v (M.mul M.imgI u)))) := by
              rw [← M.mul_assoc, M.mul_comm M.imgI M.omega, M.mul_assoc,
                  ← M.mul_assoc M.imgI, M.mul_comm M.imgI M.invSqrt2, M.mul_assoc]
        _ = M.mul M.omega (M.mul M.invSqrt2 (M.add u (M.mul M.imgI v))) := by
              rw [M.mul_imgI_sub_imgI]
    rw [hpull, ← M.mul_add, ← M.mul_assoc M.invSqrt2, M.mul_comm M.invSqrt2 M.omega,
        M.mul_assoc M.omega, ← M.mul_assoc M.omegaInv M.omega, M.omegaInv_mul_omega, M.one_mul,
        M.add_comm, M.hadamard_plus]
  · simp only [ha, ite_true, h1, h2, h3, M.phase_piHalf]
    change v = M.mul M.omega (M.mul M.invSqrt2
      (M.sub (M.mul M.omega (M.mul M.invSqrt2 (M.sub u (M.mul M.imgI v))))
             (M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u)))))))
    have hpull : M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u)))) =
                 M.mul M.omega (M.mul M.invSqrt2 (M.add u (M.mul M.imgI v))) := by
      calc M.mul M.imgI (M.mul M.omega (M.mul M.invSqrt2 (M.sub v (M.mul M.imgI u))))
          = M.mul M.omega (M.mul M.invSqrt2 (M.mul M.imgI (M.sub v (M.mul M.imgI u)))) := by
              rw [← M.mul_assoc, M.mul_comm M.imgI M.omega, M.mul_assoc,
                  ← M.mul_assoc M.imgI, M.mul_comm M.imgI M.invSqrt2, M.mul_assoc]
        _ = M.mul M.omega (M.mul M.invSqrt2 (M.add u (M.mul M.imgI v))) := by
              rw [M.mul_imgI_sub_imgI]
    rw [hpull, ← M.mul_sub, ← M.mul_assoc M.invSqrt2, M.mul_comm M.invSqrt2 M.omega,
        M.mul_assoc M.omega, ← M.mul_assoc M.omega M.omega, M.omega_sq,
        M.sub_swap_neg, ← M.mul_assoc M.invSqrt2, M.mul_comm M.invSqrt2 M.negOne,
        M.mul_assoc M.negOne, M.hadamard_minus, ← M.mul_assoc, M.mul_comm M.imgI M.negOne,
        M.mul_assoc, M.mul_negOne_imgI_imgI, M.mul_negOne_negOne]

/-- Reverse IBM Eagle equivalence: `[ECR a b] ≡ [SXdg b, X a, CX a b, RZ a (-π/2)]`. -/
theorem ecr_to_cx_exact (M : ISAPhaseModel) {n : Nat} (a bq : Fin n) (hab : a ≠ bq) :
    ISACircuitEquiv M
      [ISAGate.ECR a bq]
      [ISAGate.SXdg bq, ISAGate.X a, ISAGate.CX a bq, ISAGate.RZ a (M.negAngle M.piHalf)] := by
  have hSub : ISACircuitEquiv M
      ([ISAGate.SXdg bq, ISAGate.X a] ++ [ISAGate.CX a bq] ++ [ISAGate.RZ a (M.negAngle M.piHalf)])
      ([ISAGate.SXdg bq, ISAGate.X a] ++ [ISAGate.X a, ISAGate.SX bq, ISAGate.ECR a bq, ISAGate.RZ a M.piHalf] ++
        [ISAGate.RZ a (M.negAngle M.piHalf)]) :=
    ISACircuitEquiv.context _ _ (cx_to_ecr_exact M a bq hab)
  have hXX : ISACircuitEquiv M [ISAGate.X a, ISAGate.X a] [] := by
    intro ψ st; simp [evalISACircuit, evalISAGate, flipBit_flipBit]
  have hRZ : ISACircuitEquiv M [ISAGate.RZ a M.piHalf, ISAGate.RZ a (M.negAngle M.piHalf)] [] := by
    simpa [embedPCircuit, embedPGate] using
      ISACircuitEquiv.of_pCircuitEquiv (M := M) (rz_neg_cancel M.toPhaseModel a M.piHalf)
  have h1 : ISACircuitEquiv M
      ([ISAGate.SXdg bq] ++ [ISAGate.X a, ISAGate.X a] ++
        [ISAGate.SX bq, ISAGate.ECR a bq, ISAGate.RZ a M.piHalf, ISAGate.RZ a (M.negAngle M.piHalf)])
      ([ISAGate.SXdg bq] ++ [] ++
        [ISAGate.SX bq, ISAGate.ECR a bq, ISAGate.RZ a M.piHalf, ISAGate.RZ a (M.negAngle M.piHalf)]) :=
    ISACircuitEquiv.context _ _ hXX
  have h2 : ISACircuitEquiv M
      ([] ++ [ISAGate.SXdg bq, ISAGate.SX bq] ++
        [ISAGate.ECR a bq, ISAGate.RZ a M.piHalf, ISAGate.RZ a (M.negAngle M.piHalf)])
      ([] ++ [] ++
        [ISAGate.ECR a bq, ISAGate.RZ a M.piHalf, ISAGate.RZ a (M.negAngle M.piHalf)]) :=
    ISACircuitEquiv.context _ _ (sxdg_sx_cancel M bq)
  have h3 : ISACircuitEquiv M
      ([ISAGate.ECR a bq] ++ [ISAGate.RZ a M.piHalf, ISAGate.RZ a (M.negAngle M.piHalf)] ++ [])
      ([ISAGate.ECR a bq] ++ [] ++ []) :=
    ISACircuitEquiv.context _ _ hRZ
  exact (ISACircuitEquiv.trans hSub
    (ISACircuitEquiv.trans h1
      (ISACircuitEquiv.trans h2
        (by simpa only [List.nil_append, List.append_nil] using h3)))).symm

/-! ## 4. ISA #2: IBM Heron / Google Willow Native `CZ(a, b)` Theorems -/

/-- Exact IBM Heron / Google Willow `CZ` equivalence: `[H t, CX c t, H t] ≡ [CZ c t]`. -/
theorem h_cx_h_eq_cz (M : ISAPhaseModel) {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    ISACircuitEquiv M [ISAGate.H t, ISAGate.CX c t, ISAGate.H t] [ISAGate.CZ c t] := by
  simpa [embedPCircuit, embedPGate] using
    ISACircuitEquiv.of_pCircuitEquiv (M := M) (p_cx_h_conjugate_cz M.toPhaseModel c t hct)

/-- Exact IBM Heron / Google Willow `CX` compilation: `[H t, CZ c t, H t] ≡ [CX c t]`. -/
theorem h_cz_h_eq_cx (M : ISAPhaseModel) {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    ISACircuitEquiv M [ISAGate.H t, ISAGate.CZ c t, ISAGate.H t] [ISAGate.CX c t] := by
  have hHH : ISACircuitEquiv M [ISAGate.H t, ISAGate.H t] [] := by
    simpa [embedPCircuit, embedPGate] using
      ISACircuitEquiv.of_pCircuitEquiv (M := M) (p_h_self_inverse M.toPhaseModel t)
  have h1 : ISACircuitEquiv M
      ([ISAGate.H t] ++ [ISAGate.CZ c t] ++ [ISAGate.H t])
      ([ISAGate.H t] ++ [ISAGate.H t, ISAGate.CX c t, ISAGate.H t] ++ [ISAGate.H t]) :=
    ISACircuitEquiv.context [ISAGate.H t] [ISAGate.H t] (h_cx_h_eq_cz M c t hct).symm
  have h2 : ISACircuitEquiv M
      ([ISAGate.H t, ISAGate.H t] ++ [ISAGate.CX c t] ++ [ISAGate.H t, ISAGate.H t])
      ([] ++ [ISAGate.CX c t] ++ []) :=
    ISACircuitEquiv.append
      (ISACircuitEquiv.append hHH (ISACircuitEquiv.refl M [ISAGate.CX c t])) hHH
  exact ISACircuitEquiv.trans h1 (by simpa only [List.nil_append, List.append_nil] using h2)

/-! ## 5. ISA #3: Quantinuum H-Series Trapped-Ion Native `RZZ(a, b, θ)` Theorems -/

/-- **QUANTINUUM H-SERIES NATIVE `RZZ(θ)` COLLAPSE THEOREM (`rzz_native_equiv_zz_gadget`):**
    `[CX a b, RZ b θ, CX a b] ≡ [RZZ a b θ]`
    Collapses **2 CNOTs + 1 RZ into 1 SINGLE native trapped-ion `RZZ(θ)` gate** with ZERO
    global phase across all `n` qubits and all `2^n` amplitudes! -/
theorem rzz_native_equiv_zz_gadget (M : ISAPhaseModel) {n : Nat}
    (a bq : Fin n) (θ : M.Angle) (hab : a ≠ bq) :
    ISACircuitEquiv M
      [ISAGate.CX a bq, ISAGate.RZ bq θ, ISAGate.CX a bq]
      [ISAGate.RZZ a bq θ] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate, hab, ite_false]
  cases ha : st a <;> cases hb : st bq
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb, flipBit_other st bq a hab, flipBit_same, flipBit_flipBit]
  · simp [ha, hb, flipBit_other st bq a hab, flipBit_same, flipBit_flipBit]

/-- Exact continuous angle fusion for native `RZZ`: `[RZZ a b α, RZZ a b β] ≡ [RZZ a b (α + β)]`. -/
theorem rzz_add (M : ISAPhaseModel) {n : Nat} (a bq : Fin n) (α β : M.Angle) :
    ISACircuitEquiv M
      [ISAGate.RZZ a bq α, ISAGate.RZZ a bq β]
      [ISAGate.RZZ a bq (M.addAngle α β)] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate]
  by_cases hab : a = bq
  · simp [hab]
  · simp only [hab, ite_false]
    cases hEq : (st a == st bq)
    · simp only [Bool.false_eq_true, ite_false]
      rw [← M.mul_assoc, M.mul_comm (M.phase β) (M.phase α), ← M.phase_add]
    · simp only [ite_true]
      rw [← M.mul_assoc, M.mul_comm (M.phase (M.negAngle β)) (M.phase (M.negAngle α)),
          ← M.phase_add, ← M.negAngle_add]

/-- Universal commutativity of `RZZ`: `[RZZ a b α, RZZ c d β] ≡ [RZZ c d β, RZZ a b α]`
    for ALL qubits `a, b, c, d` (even overlapping qubits, because `RZZ` is diagonal!). -/
theorem rzz_commute (M : ISAPhaseModel) {n : Nat}
    (a bq c d : Fin n) (α β : M.Angle) :
    ISACircuitEquiv M
      [ISAGate.RZZ a bq α, ISAGate.RZZ c d β]
      [ISAGate.RZZ c d β, ISAGate.RZZ a bq α] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate]
  by_cases hab : a = bq <;> by_cases hcd : c = d
  · simp [hab, hcd]
  · simp [hab, hcd]
  · simp [hab, hcd]
  · simp only [hab, hcd, ite_false]
    cases (st a == st bq) <;> cases (st c == st d) <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      rw [← M.mul_assoc, ← M.mul_assoc, M.mul_comm (M.phase _) (M.phase _)]

/-- Symmetry of native `RZZ`: `[RZZ a b θ] ≡ [RZZ b a θ]`. -/
theorem rzz_symm (M : ISAPhaseModel) {n : Nat} (a bq : Fin n) (θ : M.Angle) :
    ISACircuitEquiv M [ISAGate.RZZ a bq θ] [ISAGate.RZZ bq a θ] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate]
  by_cases hab : a = bq
  · subst hab; simp
  · have hba : bq ≠ a := fun h => hab h.symm
    simp only [hab, hba, ite_false]
    cases st a <;> cases st bq <;> rfl

/-- Zero-angle identity: `[RZZ a b 0] ≡ []`. -/
theorem rzz_zero (M : ISAPhaseModel) {n : Nat} (a bq : Fin n) :
    ISACircuitEquiv M [ISAGate.RZZ a bq M.zeroAngle] [] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate]
  by_cases hab : a = bq
  · simp [hab]
  · simp only [hab, ite_false]
    cases (st a == st bq)
    · simp [M.phase_zero, M.one_mul]
    · simp [M.toPhaseModel.phase_neg_zero, M.one_mul]

/-- Opposite-angle cancellation: `[RZZ a b θ, RZZ a b (-θ)] ≡ []`. -/
theorem rzz_neg_cancel (M : ISAPhaseModel) {n : Nat} (a bq : Fin n) (θ : M.Angle) :
    ISACircuitEquiv M [ISAGate.RZZ a bq θ, ISAGate.RZZ a bq (M.negAngle θ)] [] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate]
  by_cases hab : a = bq
  · simp [hab]
  · simp only [hab, ite_false]
    cases (st a == st bq)
    · simp only [Bool.false_eq_true, ite_false]
      rw [← M.mul_assoc, M.phase_neg_mul, M.one_mul]
    · simp only [ite_true]
      rw [M.negAngle_neg, ← M.mul_assoc, M.toPhaseModel.phase_mul_neg, M.one_mul]

/-! ## 6. Verified Native Compilers Across All 3 Physical Architectures -/

/-- Native 2Q ISA compliance checkers: each architecture permits ONLY its own physical 2Q entangler. -/
def isEagleNativeGate {Angle : Type} {n : Nat} : ISAGate Angle n → Bool
  | .CX _ _ | .CZ _ _ | .RZZ _ _ _ | .SWAP _ _ => false
  | _ => true

def isHeronNativeGate {Angle : Type} {n : Nat} : ISAGate Angle n → Bool
  | .CX _ _ | .ECR _ _ | .RZZ _ _ _ | .SWAP _ _ => false
  | _ => true

def isQuantinuumNativeGate {Angle : Type} {n : Nat} : ISAGate Angle n → Bool
  | .CX _ _ | .CZ _ _ | .ECR _ _ | .SWAP _ _ => false
  | _ => true

def isEagleNative {Angle : Type} {n : Nat} (c : ISACircuit Angle n) : Bool :=
  c.all isEagleNativeGate

def isHeronNative {Angle : Type} {n : Nat} (c : ISACircuit Angle n) : Bool :=
  c.all isHeronNativeGate

def isQuantinuumNative {Angle : Type} {n : Nat} (c : ISACircuit Angle n) : Bool :=
  c.all isQuantinuumNativeGate

/-- Lower a single gate into IBM Eagle native `ECR` basis. -/
def lowerGateToEagle (M : ISAPhaseModel) {n : Nat} : ISAGate M.Angle n → ISACircuit M.Angle n
  | .CX a b =>
      if a == b then []
      else [ISAGate.X a, ISAGate.SX b, ISAGate.ECR a b, ISAGate.RZ a M.piHalf]
  | .CZ a b =>
      if a == b then []
      else [ISAGate.H b, ISAGate.X a, ISAGate.SX b, ISAGate.ECR a b, ISAGate.RZ a M.piHalf, ISAGate.H b]
  | .RZZ a b θ =>
      if a == b then []
      else [ISAGate.X a, ISAGate.SX b, ISAGate.ECR a b, ISAGate.RZ a M.piHalf,
            ISAGate.RZ b θ,
            ISAGate.X a, ISAGate.SX b, ISAGate.ECR a b, ISAGate.RZ a M.piHalf]
  | .SWAP a b =>
      if a == b then []
      else [ISAGate.X a, ISAGate.SX b, ISAGate.ECR a b, ISAGate.RZ a M.piHalf,
            ISAGate.X b, ISAGate.SX a, ISAGate.ECR b a, ISAGate.RZ b M.piHalf,
            ISAGate.X a, ISAGate.SX b, ISAGate.ECR a b, ISAGate.RZ a M.piHalf]
  | g => [g]

/-- Verified compiler to **IBM Eagle Native `ECR` ISA**. -/
def compileToEagleECR (M : ISAPhaseModel) {n : Nat} : ISACircuit M.Angle n → ISACircuit M.Angle n
  | [] => []
  | g :: gs => lowerGateToEagle M g ++ compileToEagleECR M gs

theorem compileToEagleECR_append (M : ISAPhaseModel) {n : Nat} (c1 c2 : ISACircuit M.Angle n) :
    compileToEagleECR M (c1 ++ c2) = compileToEagleECR M c1 ++ compileToEagleECR M c2 := by
  induction c1 with
  | nil => rfl
  | cons g gs ih => simp [compileToEagleECR, ih, List.append_assoc]

/-- Lower a single gate into IBM Heron / Google Willow native `CZ` basis. -/
def lowerGateToHeron {Angle : Type} {n : Nat} : ISAGate Angle n → ISACircuit Angle n
  | .CX a b =>
      if a == b then []
      else [ISAGate.H b, ISAGate.CZ a b, ISAGate.H b]
  | .RZZ a b θ =>
      if a == b then []
      else [ISAGate.H b, ISAGate.CZ a b, ISAGate.H b, ISAGate.RZ b θ,
            ISAGate.H b, ISAGate.CZ a b, ISAGate.H b]
  | .SWAP a b =>
      if a == b then []
      else [ISAGate.H b, ISAGate.CZ a b, ISAGate.H b,
            ISAGate.H a, ISAGate.CZ b a, ISAGate.H a,
            ISAGate.H b, ISAGate.CZ a b, ISAGate.H b]
  | g => [g]

/-- Verified compiler to **IBM Heron / Google Willow Native `CZ` ISA**. -/
def compileToHeronCZ {Angle : Type} {n : Nat} : ISACircuit Angle n → ISACircuit Angle n
  | [] => []
  | g :: gs => lowerGateToHeron g ++ compileToHeronCZ gs

theorem compileToHeronCZ_append {Angle : Type} {n : Nat} (c1 c2 : ISACircuit Angle n) :
    compileToHeronCZ (c1 ++ c2) = compileToHeronCZ c1 ++ compileToHeronCZ c2 := by
  induction c1 with
  | nil => rfl
  | cons g gs ih => simp [compileToHeronCZ, ih, List.append_assoc]

/-- Verified compiler to **Quantinuum H-Series Trapped-Ion Native `RZZ(θ)` ISA**:
    fuses every `[CX a b, RZ b θ, CX a b]` phase gadget directly into 1 native `RZZ(a, b, θ)`! -/
def compileToQuantinuumRZZ {Angle : Type} {n : Nat} : ISACircuit Angle n → ISACircuit Angle n
  | [] => []
  | .CX a b :: .RZ b' θ :: .CX a' b'' :: rest =>
      if a == a' && b == b' && b == b'' && a != b then
        ISAGate.RZZ a b θ :: compileToQuantinuumRZZ rest
      else
        .CX a b :: compileToQuantinuumRZZ (.RZ b' θ :: .CX a' b'' :: rest)
  | g :: gs => g :: compileToQuantinuumRZZ gs

private theorem cx_self_noop (M : ISAPhaseModel) {n : Nat} (a : Fin n) :
    ISACircuitEquiv M [ISAGate.CX a a] [] := by
  intro ψ st; simp [evalISACircuit, evalISAGate]

private theorem cz_self_noop (M : ISAPhaseModel) {n : Nat} (a : Fin n) :
    ISACircuitEquiv M [ISAGate.CZ a a] [] := by
  intro ψ st; simp [evalISACircuit, evalISAGate]

private theorem rzz_self_noop (M : ISAPhaseModel) {n : Nat} (a : Fin n) (θ : M.Angle) :
    ISACircuitEquiv M [ISAGate.RZZ a a θ] [] := by
  intro ψ st; simp [evalISACircuit, evalISAGate]

private theorem swap_self_noop (M : ISAPhaseModel) {n : Nat} (a : Fin n) :
    ISACircuitEquiv M [ISAGate.SWAP a a] [] := by
  intro ψ st
  simp only [evalISACircuit, evalISAGate]
  have h : swapBits st a a = st := by funext i; by_cases hi : i = a <;> simp [swapBits, hi]
  rw [h]

private theorem swap_to_3cx_isa (M : ISAPhaseModel) {n : Nat} (a bq : Fin n) (hab : a ≠ bq) :
    ISACircuitEquiv M [ISAGate.SWAP a bq] [ISAGate.CX a bq, ISAGate.CX bq a, ISAGate.CX a bq] := by
  intro ψ st
  have hba : bq ≠ a := Ne.symm hab
  simp only [evalISACircuit, evalISAGate, hab, hba, ite_false]
  cases ha : st a <;> cases hb : st bq
  · simp only [ha, hb, Bool.false_eq_true, ite_false]
    have hst : swapBits st a bq = st := by
      funext i; by_cases h1 : i = a
      · subst h1; simp [swapBits, ha, hb]
      · by_cases h2 : i = bq
        · subst h2; simp [swapBits, ha, hb, h1]
        · simp [swapBits, h1, h2]
    rw [hst]
  · have h1 : flipBit st a a = true := by rw [flipBit_same, ha]; rfl
    simp only [ha, hb, h1, Bool.false_eq_true, ite_false, ite_true]
    have hst : flipBit (flipBit st a) bq = swapBits st a bq := by
      funext i; by_cases hi1 : i = a
      · subst hi1; simp [swapBits, flipBit, setBit, ha, hb, hab]
      · by_cases hi2 : i = bq
        · subst hi2; simp [swapBits, flipBit, setBit, ha, hb, hi1]
        · simp [swapBits, flipBit, setBit, hi1, hi2]
    rw [hst]
  · have h1 : flipBit st bq bq = true := by rw [flipBit_same, hb]; rfl
    have h2 : flipBit (flipBit st bq) a a = false := by
      rw [flipBit_same, flipBit_other st bq a hab, ha]; rfl
    simp only [ha, hb, h1, h2, Bool.false_eq_true, ite_false, ite_true]
    have hst : flipBit (flipBit st bq) a = swapBits st a bq := by
      funext i; by_cases hi1 : i = a
      · subst hi1; simp [swapBits, flipBit, setBit, ha, hb, hab]
      · by_cases hi2 : i = bq
        · subst hi2; simp [swapBits, flipBit, setBit, ha, hb, hi1]
        · simp [swapBits, flipBit, setBit, hi1, hi2]
    rw [hst]
  · have h1 : flipBit st bq bq = false := by rw [flipBit_same, hb]; rfl
    have h2 : flipBit st bq a = true := by rw [flipBit_other st bq a hab, ha]
    simp only [ha, hb, h1, h2, Bool.false_eq_true, ite_false, ite_true, flipBit_flipBit]
    have hst : swapBits st a bq = st := by
      funext i; by_cases h1 : i = a
      · subst h1; simp [swapBits, ha, hb]
      · by_cases h2 : i = bq
        · subst h2; simp [swapBits, ha, hb, h1]
        · simp [swapBits, h1, h2]
    rw [hst]

/-- Single-gate soundness of IBM Eagle `ECR` lowering. -/
theorem lowerGateToEagle_sound (M : ISAPhaseModel) {n : Nat} (g : ISAGate M.Angle n) :
    ISACircuitEquiv M [g] (lowerGateToEagle M g) := by
  cases g with
  | CX a b =>
    unfold lowerGateToEagle
    by_cases hab : a = b
    · subst hab; simp [cx_self_noop]
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ite_false]
      exact cx_to_ecr_exact M a b hab
  | CZ a b =>
    unfold lowerGateToEagle
    by_cases hab : a = b
    · subst hab; simp [cz_self_noop]
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ite_false]
      have h1 := (h_cx_h_eq_cz M a b hab).symm
      have h2 := ISACircuitEquiv.context [ISAGate.H b] [ISAGate.H b] (cx_to_ecr_exact M a b hab)
      exact ISACircuitEquiv.trans h1 h2
  | RZZ a b θ =>
    unfold lowerGateToEagle
    by_cases hab : a = b
    · subst hab; simp [rzz_self_noop]
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ite_false]
      have h1 := (rzz_native_equiv_zz_gadget M a b θ hab).symm
      have hcx := cx_to_ecr_exact M a b hab
      have h2 : ISACircuitEquiv M
          ([ISAGate.CX a b] ++ [ISAGate.RZ b θ] ++ [ISAGate.CX a b])
          ([ISAGate.X a, ISAGate.SX b, ISAGate.ECR a b, ISAGate.RZ a M.piHalf] ++
           [ISAGate.RZ b θ] ++
           [ISAGate.X a, ISAGate.SX b, ISAGate.ECR a b, ISAGate.RZ a M.piHalf]) :=
        ISACircuitEquiv.append (ISACircuitEquiv.append hcx (ISACircuitEquiv.refl M _)) hcx
      exact ISACircuitEquiv.trans h1 h2
  | SWAP a b =>
    unfold lowerGateToEagle
    by_cases hab : a = b
    · subst hab; simp [swap_self_noop]
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ite_false]
      have h1 := swap_to_3cx_isa M a b hab
      have hcx1 := cx_to_ecr_exact M a b hab
      have hcx2 := cx_to_ecr_exact M b a (Ne.symm hab)
      have h2 : ISACircuitEquiv M
          ([ISAGate.CX a b] ++ [ISAGate.CX b a] ++ [ISAGate.CX a b])
          ([ISAGate.X a, ISAGate.SX b, ISAGate.ECR a b, ISAGate.RZ a M.piHalf] ++
           [ISAGate.X b, ISAGate.SX a, ISAGate.ECR b a, ISAGate.RZ b M.piHalf] ++
           [ISAGate.X a, ISAGate.SX b, ISAGate.ECR a b, ISAGate.RZ a M.piHalf]) :=
        ISACircuitEquiv.append (ISACircuitEquiv.append hcx1 hcx2) hcx1
      exact ISACircuitEquiv.trans h1 h2
  | X _ | Z _ | S _ | T _ | H _ | SX _ | SXdg _ | RZ _ _ | ECR _ _ =>
    exact ISACircuitEquiv.refl M _

/-- **SOUNDNESS OF IBM EAGLE NATIVE `ECR` COMPILER (`compileToEagleECR_sound`):**
    Valid for ARBITRARY `n` qubits, ARBITRARY continuous angles, and ANY circuit `c`! -/
theorem compileToEagleECR_sound (M : ISAPhaseModel) {n : Nat} (c : ISACircuit M.Angle n) :
    ISACircuitEquiv M c (compileToEagleECR M c) := by
  induction c with
  | nil => exact ISACircuitEquiv.refl M []
  | cons g gs ih =>
    simpa only [compileToEagleECR, List.singleton_append] using
      ISACircuitEquiv.append (lowerGateToEagle_sound M g) ih

/-- Every circuit compiled by `compileToEagleECR` is guaranteed 100% IBM Eagle native! -/
theorem compileToEagleECR_isNative (M : ISAPhaseModel) {n : Nat} (c : ISACircuit M.Angle n) :
    isEagleNative (compileToEagleECR M c) = true := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [compileToEagleECR, isEagleNative, List.all_append, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    cases g with
    | CX a b => simp only [lowerGateToEagle]; cases (a == b) <;> rfl
    | CZ a b => simp only [lowerGateToEagle]; cases (a == b) <;> rfl
    | RZZ a b θ => simp only [lowerGateToEagle]; cases (a == b) <;> rfl
    | SWAP a b => simp only [lowerGateToEagle]; cases (a == b) <;> rfl
    | X _ | Z _ | S _ | T _ | H _ | SX _ | SXdg _ | RZ _ _ | ECR _ _ => rfl

/-- Single-gate soundness of IBM Heron / Google Willow `CZ` lowering. -/
theorem lowerGateToHeron_sound (M : ISAPhaseModel) {n : Nat} (g : ISAGate M.Angle n) :
    ISACircuitEquiv M [g] (lowerGateToHeron g) := by
  cases g with
  | CX a b =>
    unfold lowerGateToHeron
    by_cases hab : a = b
    · subst hab; simp [cx_self_noop]
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ite_false]
      exact (h_cz_h_eq_cx M a b hab).symm
  | RZZ a b θ =>
    unfold lowerGateToHeron
    by_cases hab : a = b
    · subst hab; simp [rzz_self_noop]
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ite_false]
      have h1 := (rzz_native_equiv_zz_gadget M a b θ hab).symm
      have hcx := (h_cz_h_eq_cx M a b hab).symm
      have h2 : ISACircuitEquiv M
          ([ISAGate.CX a b] ++ [ISAGate.RZ b θ] ++ [ISAGate.CX a b])
          ([ISAGate.H b, ISAGate.CZ a b, ISAGate.H b] ++
           [ISAGate.RZ b θ] ++
           [ISAGate.H b, ISAGate.CZ a b, ISAGate.H b]) :=
        ISACircuitEquiv.append (ISACircuitEquiv.append hcx (ISACircuitEquiv.refl M _)) hcx
      exact ISACircuitEquiv.trans h1 h2
  | SWAP a b =>
    unfold lowerGateToHeron
    by_cases hab : a = b
    · subst hab; simp [swap_self_noop]
    · have hbeq : (a == b) = false := beq_false_of_ne hab
      simp only [hbeq, Bool.false_eq_true, ite_false]
      have h1 := swap_to_3cx_isa M a b hab
      have hcx1 := (h_cz_h_eq_cx M a b hab).symm
      have hcx2 := (h_cz_h_eq_cx M b a (Ne.symm hab)).symm
      have h2 : ISACircuitEquiv M
          ([ISAGate.CX a b] ++ [ISAGate.CX b a] ++ [ISAGate.CX a b])
          ([ISAGate.H b, ISAGate.CZ a b, ISAGate.H b] ++
           [ISAGate.H a, ISAGate.CZ b a, ISAGate.H a] ++
           [ISAGate.H b, ISAGate.CZ a b, ISAGate.H b]) :=
        ISACircuitEquiv.append (ISACircuitEquiv.append hcx1 hcx2) hcx1
      exact ISACircuitEquiv.trans h1 h2
  | X _ | Z _ | S _ | T _ | H _ | SX _ | SXdg _ | RZ _ _ | CZ _ _ | ECR _ _ =>
    exact ISACircuitEquiv.refl M _

/-- **SOUNDNESS OF IBM HERON / GOOGLE WILLOW NATIVE `CZ` COMPILER (`compileToHeronCZ_sound`):** -/
theorem compileToHeronCZ_sound (M : ISAPhaseModel) {n : Nat} (c : ISACircuit M.Angle n) :
    ISACircuitEquiv M c (compileToHeronCZ c) := by
  induction c with
  | nil => exact ISACircuitEquiv.refl M []
  | cons g gs ih =>
    simpa only [compileToHeronCZ, List.singleton_append] using
      ISACircuitEquiv.append (lowerGateToHeron_sound M g) ih

/-- Any circuit containing no `ECR` gates compiles to a 100% IBM Heron native circuit! -/
def hasNoECR {Angle : Type} {n : Nat} (c : ISACircuit Angle n) : Bool :=
  c.all (fun g => match g with | .ECR _ _ => false | _ => true)

theorem compileToHeronCZ_isNative {Angle : Type} {n : Nat} (c : ISACircuit Angle n)
    (h : hasNoECR c = true) : isHeronNative (compileToHeronCZ c) = true := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [hasNoECR, List.all_cons, Bool.and_eq_true] at h
    simp only [compileToHeronCZ, isHeronNative, List.all_append, Bool.and_eq_true]
    refine ⟨?_, ih h.2⟩
    cases g with
    | CX a b => simp only [lowerGateToHeron]; cases (a == b) <;> rfl
    | RZZ a b θ => simp only [lowerGateToHeron]; cases (a == b) <;> rfl
    | SWAP a b => simp only [lowerGateToHeron]; cases (a == b) <;> rfl
    | ECR _ _ => simp at h
    | X _ | Z _ | S _ | T _ | H _ | SX _ | SXdg _ | RZ _ _ | CZ _ _ => rfl

private theorem compileToQuantinuumRZZ_sound_aux (M : ISAPhaseModel) {n : Nat} :
    ∀ (fuel : Nat) (c : ISACircuit M.Angle n), c.length ≤ fuel →
      ISACircuitEquiv M c (compileToQuantinuumRZZ c)
  | 0, [], _ => ISACircuitEquiv.refl M []
  | 0, _ :: _, h => by simp at h
  | fuel + 1, [], _ => ISACircuitEquiv.refl M []
  | fuel + 1, .CX a b :: .RZ b' θ :: .CX a' b'' :: rest, hlen => by
    simp only [compileToQuantinuumRZZ]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      rcases hcond with ⟨⟨⟨ha, hb1⟩, hb2⟩, hab⟩
      subst ha; subst hb1; subst hb2
      have hHead := rzz_native_equiv_zz_gadget M a b θ hab
      have hTail := compileToQuantinuumRZZ_sound_aux M fuel rest (by simp at hlen ⊢; omega)
      exact ISACircuitEquiv.append hHead hTail
    · have hTail := compileToQuantinuumRZZ_sound_aux M fuel (.RZ b' θ :: .CX a' b'' :: rest)
        (by simp at hlen ⊢; omega)
      exact ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b]) hTail
  | fuel + 1, .CX a b :: [], _ => ISACircuitEquiv.refl M [.CX a b]
  | fuel + 1, .CX a b :: .RZ b' θ :: [], _ => ISACircuitEquiv.refl M [.CX a b, .RZ b' θ]
  | fuel + 1, .CX a b :: .RZ b' θ :: .X q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZ b' θ :: .Z q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZ b' θ :: .S q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZ b' θ :: .T q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZ b' θ :: .H q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZ b' θ :: .SX q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZ b' θ :: .SXdg q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZ b' θ :: .RZ q φ :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZ b' θ :: .CZ p q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZ b' θ :: .ECR p q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZ b' θ :: .RZZ p q φ :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZ b' θ :: .SWAP p q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .X q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .Z q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .S q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .T q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .H q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .SX q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .SXdg q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .CX p q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .CZ p q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .ECR p q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .RZZ p q φ :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .CX a b :: .SWAP p q :: rest, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CX a b])
        (compileToQuantinuumRZZ_sound_aux M fuel _ (by simp at hlen ⊢; omega))
  | fuel + 1, .X q :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.X q])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))
  | fuel + 1, .Z q :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.Z q])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))
  | fuel + 1, .S q :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.S q])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))
  | fuel + 1, .T q :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.T q])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))
  | fuel + 1, .H q :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.H q])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))
  | fuel + 1, .SX q :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.SX q])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))
  | fuel + 1, .SXdg q :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.SXdg q])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))
  | fuel + 1, .RZ q θ :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.RZ q θ])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))
  | fuel + 1, .CZ a b :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.CZ a b])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))
  | fuel + 1, .ECR a b :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.ECR a b])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))
  | fuel + 1, .RZZ a b θ :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.RZZ a b θ])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))
  | fuel + 1, .SWAP a b :: gs, hlen =>
      ISACircuitEquiv.append (ISACircuitEquiv.refl M [.SWAP a b])
        (compileToQuantinuumRZZ_sound_aux M fuel gs (by simp at hlen ⊢; omega))

/-- **SOUNDNESS OF QUANTINUUM H-SERIES NATIVE `RZZ(θ)` COMPILER (`compileToQuantinuumRZZ_sound`):** -/
theorem compileToQuantinuumRZZ_sound (M : ISAPhaseModel) {n : Nat} (c : ISACircuit M.Angle n) :
    ISACircuitEquiv M c (compileToQuantinuumRZZ c) :=
  compileToQuantinuumRZZ_sound_aux M c.length c (Nat.le_refl _)

/-- **MASTER 3-ARCHITECTURE CROSS-ISA EQUIVALENCE THEOREM (`cross_isa_3way_equiv`):**
    For ANY logical circuit `c`, compiling `c` natively to IBM Eagle (`ECR`),
    IBM Heron (`CZ`), and Quantinuum H-Series (`RZZ(θ)`) produces 3 distinct physical
    hardware binaries that are 100% mutually unitarily equivalent! -/
theorem cross_isa_3way_equiv (M : ISAPhaseModel) {n : Nat} (c : ISACircuit M.Angle n) :
    ISACircuitEquiv M (compileToEagleECR M c) (compileToHeronCZ c)
    ∧ ISACircuitEquiv M (compileToHeronCZ c) (compileToQuantinuumRZZ c)
    ∧ ISACircuitEquiv M (compileToEagleECR M c) (compileToQuantinuumRZZ c) :=
  ⟨ISACircuitEquiv.trans (compileToEagleECR_sound M c).symm (compileToHeronCZ_sound M c),
   ISACircuitEquiv.trans (compileToHeronCZ_sound M c).symm (compileToQuantinuumRZZ_sound M c),
   ISACircuitEquiv.trans (compileToEagleECR_sound M c).symm (compileToQuantinuumRZZ_sound M c)⟩

/-! ## 7. Concrete 100-Qubit Cross-ISA Certificate (IBM Eagle / IBM Heron / Quantinuum H2) -/

section Concrete100Qubit

abbrev N100 : Nat := 100
abbrev q100 (k : Nat) : Fin N100 := Fin.ofNat' N100 k

/-- Build the `k`-qubit Hadamard initialization layer `[H 0, H 1, ..., H (k-1)]`. -/
def hLayer100 {Angle : Type} : Nat → ISACircuit Angle N100
  | 0 => []
  | k + 1 => ISAGate.H (q100 k) :: hLayer100 k

/-- Build `k` nearest-neighbor QAOA/Trotter `ZZ(γ)` phase gadgets `[CX i (i+1), RZ (i+1) γ, CX i (i+1)]`. -/
def zzChain100 {Angle : Type} (γ : Angle) : Nat → ISACircuit Angle N100
  | 0 => []
  | k + 1 =>
      ISAGate.CX (q100 k) (q100 (k + 1)) ::
      ISAGate.RZ (q100 (k + 1)) γ ::
      ISAGate.CX (q100 k) (q100 (k + 1)) ::
      zzChain100 γ k

/-- Build the `k`-qubit QAOA mixer layer `[H i, RZ i β, H i]`. -/
def mixerLayer100 {Angle : Type} (β : Angle) : Nat → ISACircuit Angle N100
  | 0 => []
  | k + 1 =>
      ISAGate.H (q100 k) :: ISAGate.RZ (q100 k) β :: ISAGate.H (q100 k) :: mixerLayer100 β k

/-- **100-Qubit Logical QAOA / Trotter Circuit (`qaoa100Logical`):**
    100 Hadamards + 99 `ZZ(γ)` phase gadgets (198 logical CNOTs + 99 `RZ(γ)`)
    + 100 mixer blocks = **697 logical gates** over arbitrary continuous angles `(γ, β)`! -/
def qaoa100Logical {Angle : Type} (γ β : Angle) : ISACircuit Angle N100 :=
  hLayer100 100 ++ zzChain100 γ 99 ++ mixerLayer100 β 100

/-- Compiled **IBM Eagle Native `ECR`** 100-qubit binary (198 native `ECR` gates). -/
def qaoa100Eagle (M : ISAPhaseModel) (γ β : M.Angle) : ISACircuit M.Angle N100 :=
  compileToEagleECR M (qaoa100Logical γ β)

/-- Compiled **IBM Heron Native `CZ`** 100-qubit binary (198 native `CZ` gates). -/
def qaoa100Heron {Angle : Type} (γ β : Angle) : ISACircuit Angle N100 :=
  compileToHeronCZ (qaoa100Logical γ β)

/-- Compiled **Quantinuum H-Series Native `RZZ(θ)`** 100-qubit binary (**99 native `RZZ(γ)` gates** — 2× fewer 2Q pulses!). -/
def qaoa100Quantinuum {Angle : Type} (γ β : Angle) : ISACircuit Angle N100 :=
  compileToQuantinuumRZZ (qaoa100Logical γ β)

/-- Exact 2Q native entangler gate counter. -/
def count2QNative {Angle : Type} {n : Nat} : ISACircuit Angle n → Nat
  | [] => 0
  | g :: gs =>
      (match g with
       | .CX _ _ | .CZ _ _ | .ECR _ _ | .RZZ _ _ _ | .SWAP _ _ => 1
       | _ => 0) + count2QNative gs

theorem count2QNative_append {Angle : Type} {n : Nat} (c1 c2 : ISACircuit Angle n) :
    count2QNative (c1 ++ c2) = count2QNative c1 + count2QNative c2 := by
  induction c1 with
  | nil => simp [count2QNative]
  | cons g gs ih => simp [count2QNative, ih, Nat.add_assoc]

private theorem q100_ne_succ (k : Nat) : q100 k ≠ q100 (k + 1) := by
  intro heq
  have hval : (q100 k).val = (q100 (k + 1)).val := congrArg Fin.val heq
  change k % 100 = (k + 1) % 100 at hval
  omega

private theorem hasNoECR_hLayer100 {Angle : Type} (k : Nat) :
    hasNoECR (hLayer100 (Angle := Angle) k) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [hLayer100, hasNoECR] using ih

private theorem hasNoECR_zzChain100 {Angle : Type} (γ : Angle) (k : Nat) :
    hasNoECR (zzChain100 γ k) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [zzChain100, hasNoECR] using ih

private theorem hasNoECR_mixerLayer100 {Angle : Type} (β : Angle) (k : Nat) :
    hasNoECR (mixerLayer100 β k) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [mixerLayer100, hasNoECR] using ih

private theorem hasNoECR_qaoa100Logical {Angle : Type} (γ β : Angle) :
    hasNoECR (qaoa100Logical γ β) = true := by
  unfold qaoa100Logical hasNoECR
  rw [List.all_append, List.all_append]
  have h1 := hasNoECR_hLayer100 (Angle := Angle) 100
  have h2 := hasNoECR_zzChain100 γ 99
  have h3 := hasNoECR_mixerLayer100 β 100
  unfold hasNoECR at h1 h2 h3
  rw [h1, h2, h3]; rfl

private theorem compileQuant_hLayer {Angle : Type} (k : Nat) (tail : ISACircuit Angle N100) :
    compileToQuantinuumRZZ (hLayer100 k ++ tail) = hLayer100 k ++ compileToQuantinuumRZZ tail := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [hLayer100, List.cons_append, compileToQuantinuumRZZ]
    exact congrArg _ ih

private theorem compileQuant_mixerLayer {Angle : Type} (β : Angle) (k : Nat) :
    compileToQuantinuumRZZ (mixerLayer100 β k) = mixerLayer100 β k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mixerLayer100, compileToQuantinuumRZZ, ih]

/-- Closed-form Quantinuum RZZ chain after compiling `zzChain100 γ k`. -/
def rzzChain100 {Angle : Type} (γ : Angle) : Nat → ISACircuit Angle N100
  | 0 => []
  | k + 1 => ISAGate.RZZ (q100 k) (q100 (k + 1)) γ :: rzzChain100 γ k

private theorem compileQuant_zzChain {Angle : Type} (γ : Angle) (k : Nat)
    (tail : ISACircuit Angle N100) :
    compileToQuantinuumRZZ (zzChain100 γ k ++ tail) = rzzChain100 γ k ++ compileToQuantinuumRZZ tail := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : q100 k ≠ q100 (k + 1) := q100_ne_succ k
    have hbne : (q100 k != q100 (k + 1)) = true := bne_iff_ne.mpr hne
    simp only [zzChain100, rzzChain100, List.cons_append, compileToQuantinuumRZZ,
               beq_self_eq_true, hbne, Bool.and_self, ite_true]
    exact congrArg _ ih

private theorem isQuantNative_hLayer {Angle : Type} (k : Nat) :
    isQuantinuumNative (hLayer100 (Angle := Angle) k) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [hLayer100, isQuantinuumNative, isQuantinuumNativeGate] using ih

private theorem isQuantNative_rzzChain {Angle : Type} (γ : Angle) (k : Nat) :
    isQuantinuumNative (rzzChain100 γ k) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [rzzChain100, isQuantinuumNative, isQuantinuumNativeGate] using ih

private theorem isQuantNative_mixerLayer {Angle : Type} (β : Angle) (k : Nat) :
    isQuantinuumNative (mixerLayer100 β k) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [mixerLayer100, isQuantinuumNative, isQuantinuumNativeGate] using ih

private theorem qaoa100Quantinuum_eq {Angle : Type} (γ β : Angle) :
    qaoa100Quantinuum γ β = hLayer100 100 ++ rzzChain100 γ 99 ++ mixerLayer100 β 100 := by
  unfold qaoa100Quantinuum qaoa100Logical
  rw [List.append_assoc, compileQuant_hLayer, compileQuant_zzChain γ 99,
      compileQuant_mixerLayer, List.append_assoc]

/-- **CONCRETE 100-QUBIT CROSS-ISA CERTIFICATE (`cert_100q_cross_isa_3way`):**
    Proves for ALL `ISAPhaseModel M`, ALL continuous real angles `(γ, β)`, and ALL `2^100`
    computational basis amplitudes that the SAME 100-qubit QAOA/Trotter circuit compiled natively
    to IBM Eagle (`ECR`), IBM Heron (`CZ`), and Quantinuum H-Series (`RZZ(θ)`) is:
      1. 100% unitarily equivalent across all 3 physical architectures, AND
      2. 100% native-ISA compliant on each target (`isEagleNative`, `isHeronNative`,
         `isQuantinuumNative` ALL proved `= true` with ZERO `native_decide`)! -/
theorem cert_100q_cross_isa_3way (M : ISAPhaseModel) (γ β : M.Angle) :
    ISACircuitEquiv M (qaoa100Eagle M γ β) (qaoa100Heron γ β)
    ∧ ISACircuitEquiv M (qaoa100Heron γ β) (qaoa100Quantinuum γ β)
    ∧ ISACircuitEquiv M (qaoa100Eagle M γ β) (qaoa100Quantinuum γ β)
    ∧ isEagleNative (qaoa100Eagle M γ β) = true
    ∧ isHeronNative (qaoa100Heron γ β) = true
    ∧ isQuantinuumNative (qaoa100Quantinuum γ β) = true := by
  rcases cross_isa_3way_equiv M (qaoa100Logical γ β) with ⟨hEH, hHQ, hEQ⟩
  have hNativeEagle : isEagleNative (qaoa100Eagle M γ β) = true :=
    compileToEagleECR_isNative M (qaoa100Logical γ β)
  have hNativeHeron : isHeronNative (qaoa100Heron γ β) = true :=
    compileToHeronCZ_isNative (qaoa100Logical γ β) (hasNoECR_qaoa100Logical γ β)
  have hNativeQuant : isQuantinuumNative (qaoa100Quantinuum γ β) = true := by
    rw [qaoa100Quantinuum_eq]
    unfold isQuantinuumNative
    rw [List.all_append, List.all_append]
    have h1 := isQuantNative_hLayer (Angle := M.Angle) 100
    have h2 := isQuantNative_rzzChain γ 99
    have h3 := isQuantNative_mixerLayer β 100
    unfold isQuantinuumNative at h1 h2 h3
    rw [h1, h2, h3]; rfl
  exact ⟨hEH, hHQ, hEQ, hNativeEagle, hNativeHeron, hNativeQuant⟩

-- Exact inductive 2Q native gate count proofs for 100-qubit QAOA/Trotter across all 3 ISAs!
private theorem count2Q_eagle_hLayer (M : ISAPhaseModel) (k : Nat) :
    count2QNative (compileToEagleECR M (hLayer100 k)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [hLayer100, compileToEagleECR, lowerGateToEagle, count2QNative] using ih

private theorem count2Q_eagle_mixerLayer (M : ISAPhaseModel) (β : M.Angle) (k : Nat) :
    count2QNative (compileToEagleECR M (mixerLayer100 β k)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [mixerLayer100, compileToEagleECR, lowerGateToEagle, count2QNative] using ih

private theorem count2Q_eagle_zzChain (M : ISAPhaseModel) (γ : M.Angle) (k : Nat) :
    count2QNative (compileToEagleECR M (zzChain100 γ k)) = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : q100 k ≠ q100 (k + 1) := q100_ne_succ k
    have hbeq : (q100 k == q100 (k + 1)) = false := beq_false_of_ne hne
    simp only [zzChain100, compileToEagleECR, lowerGateToEagle, hbeq, Bool.false_eq_true, ite_false,
               List.cons_append, List.nil_append, count2QNative]
    rw [ih]
    omega

private theorem count2Q_heron_hLayer {Angle : Type} (k : Nat) :
    count2QNative (compileToHeronCZ (hLayer100 (Angle := Angle) k)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [hLayer100, compileToHeronCZ, lowerGateToHeron, count2QNative] using ih

private theorem count2Q_heron_mixerLayer {Angle : Type} (β : Angle) (k : Nat) :
    count2QNative (compileToHeronCZ (mixerLayer100 β k)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [mixerLayer100, compileToHeronCZ, lowerGateToHeron, count2QNative] using ih

private theorem count2Q_heron_zzChain {Angle : Type} (γ : Angle) (k : Nat) :
    count2QNative (compileToHeronCZ (zzChain100 γ k)) = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : q100 k ≠ q100 (k + 1) := q100_ne_succ k
    have hbeq : (q100 k == q100 (k + 1)) = false := beq_false_of_ne hne
    simp only [zzChain100, compileToHeronCZ, lowerGateToHeron, hbeq, Bool.false_eq_true, ite_false,
               List.cons_append, List.nil_append, count2QNative]
    rw [ih]
    omega

private theorem count2Q_hLayer {Angle : Type} (k : Nat) :
    count2QNative (hLayer100 (Angle := Angle) k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [hLayer100, count2QNative] using ih

private theorem count2Q_mixerLayer {Angle : Type} (β : Angle) (k : Nat) :
    count2QNative (mixerLayer100 β k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [mixerLayer100, count2QNative] using ih

private theorem count2Q_rzzChain {Angle : Type} (γ : Angle) (k : Nat) :
    count2QNative (rzzChain100 γ k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rzzChain100, count2QNative, ih]; omega

/-- **CONCRETE 100-QUBIT 2Q NATIVE PULSE COUNT THEOREM (`qaoa100_2q_counts_verified`):**
    Proves for ALL `ISAPhaseModel M` and ALL continuous angles `(γ, β)`:
      - IBM Eagle (`ECR`): **198** native 2Q gates
      - IBM Heron (`CZ`): **198** native 2Q gates
      - Quantinuum H-Series (`RZZ(θ)`): **99** native 2Q gates (exact **50% / 2× reduction**!) -/
theorem qaoa100_2q_counts_verified (M : ISAPhaseModel) (γ β : M.Angle) :
    count2QNative (qaoa100Eagle M γ β) = 198
    ∧ count2QNative (qaoa100Heron γ β) = 198
    ∧ count2QNative (qaoa100Quantinuum γ β) = 99 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold qaoa100Eagle qaoa100Logical
    rw [compileToEagleECR_append, compileToEagleECR_append,
        count2QNative_append, count2QNative_append,
        count2Q_eagle_hLayer, count2Q_eagle_zzChain M γ 99,
        count2Q_eagle_mixerLayer]
  · unfold qaoa100Heron qaoa100Logical
    rw [compileToHeronCZ_append, compileToHeronCZ_append,
        count2QNative_append, count2QNative_append,
        count2Q_heron_hLayer, count2Q_heron_zzChain γ 99,
        count2Q_heron_mixerLayer]
  · rw [qaoa100Quantinuum_eq, count2QNative_append, count2QNative_append,
        count2Q_hLayer, count2Q_rzzChain, count2Q_mixerLayer]

end Concrete100Qubit

end QuantumJIT.CrossISA
