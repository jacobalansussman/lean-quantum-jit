/-!
  QuantumJIT.Ring: Exact Dyadic Cyclotomic Ring ℤ[ω, 1/2] (ω = e^{iπ/4}, ω⁴ = -1).

  The matrix entries of the gates used by this library (X, Z, S, T, H, CX, CZ, SWAP) are
  exactly representable in this ring: no floating point, no Mathlib.  In particular
  1/√2 = (ω - ω³) / 2 lives inside ℤ[ω, 1/2].

  Scope: amplitudes are compared with `Amp.equiv` (cross-multiplying the dyadic
  denominators).  There is no `Y` gate in the core gate set, and unitarity of the gate
  semantics is not stated or proved anywhere in the library.
-/

namespace QuantumJIT

/-- Helper lemma: normalize integer polynomial identities via distributivity + AC + omega. -/
private theorem int_mul_neg_eq (a b : Int) : a * (-b) = -(a * b) := Int.mul_neg a b
private theorem int_neg_mul_eq (a b : Int) : (-a) * b = -(a * b) := Int.neg_mul a b

/-- Elements of ℤ[ω] where ω = e^{iπ/4} satisfies ω⁴ = -1:
    represents `a + b*ω + c*ω² + d*ω³`. -/
structure ZOmega where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace ZOmega

def zero   : ZOmega := ⟨0, 0, 0, 0⟩
def one    : ZOmega := ⟨1, 0, 0, 0⟩
def negOne : ZOmega := ⟨-1, 0, 0, 0⟩
def omega  : ZOmega := ⟨0, 1, 0, 0⟩       -- e^{iπ/4} (T gate phase)
def imgI   : ZOmega := ⟨0, 0, 1, 0⟩       -- ω² = i   (S gate phase)
def sqrt2  : ZOmega := ⟨0, 1, 0, -1⟩      -- ω - ω³ = √2

def add (x y : ZOmega) : ZOmega :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def neg (x : ZOmega) : ZOmega :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩

def sub (x y : ZOmega) : ZOmega :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

def mul (x y : ZOmega) : ZOmega :=
  ⟨ x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b,
    x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
    x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d,
    x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a ⟩

def scaleInt (k : Int) (x : ZOmega) : ZOmega :=
  ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩

instance : Add ZOmega := ⟨add⟩
instance : Neg ZOmega := ⟨neg⟩
instance : Sub ZOmega := ⟨sub⟩
instance : Mul ZOmega := ⟨mul⟩

@[simp] theorem add_def (x y : ZOmega) : x + y = add x y := rfl
@[simp] theorem sub_def (x y : ZOmega) : x - y = sub x y := rfl
@[simp] theorem neg_def (x : ZOmega) : -x = neg x := rfl
@[simp] theorem mul_def (x y : ZOmega) : x * y = mul x y := rfl

theorem omega_mul_omega : omega * omega = imgI := by decide
theorem imgI_mul_imgI : imgI * imgI = negOne := by decide
theorem negOne_mul_negOne : negOne * negOne = one := by decide
theorem sqrt2_sq : sqrt2 * sqrt2 = ⟨2, 0, 0, 0⟩ := by decide

theorem one_mul (x : ZOmega) : one * x = x := by
  cases x; simp [one, mul]

theorem mul_one (x : ZOmega) : x * one = x := by
  cases x; simp [one, mul]

theorem negOne_mul (x : ZOmega) : negOne * x = -x := by
  cases x; simp [negOne, mul, neg]

theorem add_comm (x y : ZOmega) : x + y = y + x := by
  cases x; cases y
  simp only [add_def, add, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mul_comm (x y : ZOmega) : x * y = y * x := by
  cases x; cases y
  simp only [mul_def, mul, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Int.mul_comm]; omega)

theorem mul_assoc (x y z : ZOmega) : (x * y) * z = x * (y * z) := by
  cases x with | mk x1 x2 x3 x4 =>
  cases y with | mk y1 y2 y3 y4 =>
  cases z with | mk z1 z2 z3 z4 =>
  simp only [mul_def, mul, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]; omega)

theorem hadamard_pair_plus (u v : ZOmega) :
    sqrt2 * (sqrt2 * (u + v) + sqrt2 * (u - v)) = scaleInt 4 u := by
  cases u; cases v
  simp only [sqrt2, add_def, add, sub_def, sub, mul_def, mul, scaleInt, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem hadamard_pair_minus (u v : ZOmega) :
    sqrt2 * (sqrt2 * (u + v) - sqrt2 * (u - v)) = scaleInt 4 v := by
  cases u; cases v
  simp only [sqrt2, add_def, add, sub_def, sub, mul_def, mul, scaleInt, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem scaleInt_mul_left (k : Int) (x y : ZOmega) :
    scaleInt k (x * y) = (scaleInt k x) * y := by
  cases x; cases y
  simp only [scaleInt, mul_def, mul, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Int.mul_sub, Int.mul_add, Int.mul_assoc]

theorem scaleInt_mul_right (k : Int) (x y : ZOmega) :
    scaleInt k (x * y) = x * (scaleInt k y) := by
  rw [mul_comm, scaleInt_mul_left, mul_comm]

theorem scaleInt_add (k : Int) (x y : ZOmega) :
    scaleInt k (x + y) = scaleInt k x + scaleInt k y := by
  cases x; cases y
  simp only [scaleInt, add_def, add, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Int.mul_add]

theorem scaleInt_sub (k : Int) (x y : ZOmega) :
    scaleInt k (x - y) = scaleInt k x - scaleInt k y := by
  cases x; cases y
  simp only [scaleInt, sub_def, sub, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Int.mul_sub]

theorem scaleInt_scaleInt (k m : Int) (x : ZOmega) :
    scaleInt k (scaleInt m x) = scaleInt (k * m) x := by
  cases x
  simp only [scaleInt, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Int.mul_assoc]

theorem pow2_pos_ne_zero (k : Nat) : (2 ^ k : Int) ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

theorem scaleInt_cancel_left (k : Int) (hk : k ≠ 0) (x y : ZOmega)
    (h : scaleInt k x = scaleInt k y) : x = y := by
  cases x; cases y
  simp only [scaleInt, ZOmega.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨Int.eq_of_mul_eq_mul_left hk h1,
         Int.eq_of_mul_eq_mul_left hk h2,
         Int.eq_of_mul_eq_mul_left hk h3,
         Int.eq_of_mul_eq_mul_left hk h4⟩

end ZOmega

/-- Dyadic cyclotomic amplitude `val / 2^exp` in ℤ[ω, 1/2].
    Semantic equality `Amp.equiv x y` checks `2^y.exp * x.val = 2^x.exp * y.val`. -/
structure Amp where
  val : ZOmega
  exp : Nat
  deriving Repr

namespace Amp

def equiv (x y : Amp) : Prop :=
  ZOmega.scaleInt (2 ^ y.exp : Int) x.val = ZOmega.scaleInt (2 ^ x.exp : Int) y.val

infix:50 " ≈ " => equiv

theorem equiv_refl (x : Amp) : x ≈ x := rfl

theorem equiv_symm {x y : Amp} (h : x ≈ y) : y ≈ x := h.symm

theorem equiv_trans {x y z : Amp} (hxy : x ≈ y) (hyz : y ≈ z) : x ≈ z := by
  unfold equiv at *
  have h1 : ZOmega.scaleInt (2 ^ z.exp : Int) (ZOmega.scaleInt (2 ^ y.exp : Int) x.val) =
            ZOmega.scaleInt (2 ^ z.exp : Int) (ZOmega.scaleInt (2 ^ x.exp : Int) y.val) :=
    congrArg (ZOmega.scaleInt (2 ^ z.exp : Int)) hxy
  have h2 : ZOmega.scaleInt (2 ^ x.exp : Int) (ZOmega.scaleInt (2 ^ z.exp : Int) y.val) =
            ZOmega.scaleInt (2 ^ x.exp : Int) (ZOmega.scaleInt (2 ^ y.exp : Int) z.val) :=
    congrArg (ZOmega.scaleInt (2 ^ x.exp : Int)) hyz
  rw [ZOmega.scaleInt_scaleInt, ZOmega.scaleInt_scaleInt] at h1 h2
  have hcomm1 : ((2 ^ z.exp : Int) * (2 ^ x.exp : Int)) = ((2 ^ x.exp : Int) * (2 ^ z.exp : Int)) :=
    Int.mul_comm _ _
  have hcomm2 : ((2 ^ z.exp : Int) * (2 ^ y.exp : Int)) = ((2 ^ y.exp : Int) * (2 ^ z.exp : Int)) :=
    Int.mul_comm _ _
  rw [hcomm1] at h1
  have h3 := h1.trans h2
  rw [hcomm2, ← ZOmega.scaleInt_scaleInt, Int.mul_comm (2 ^ x.exp : Int) (2 ^ y.exp : Int),
      ← ZOmega.scaleInt_scaleInt] at h3
  exact ZOmega.scaleInt_cancel_left (2 ^ y.exp : Int) (ZOmega.pow2_pos_ne_zero y.exp) _ _ h3

def add (x y : Amp) : Amp :=
  ⟨ZOmega.scaleInt (2 ^ y.exp : Int) x.val + ZOmega.scaleInt (2 ^ x.exp : Int) y.val,
   x.exp + y.exp⟩

def sub (x y : Amp) : Amp :=
  ⟨ZOmega.scaleInt (2 ^ y.exp : Int) x.val - ZOmega.scaleInt (2 ^ x.exp : Int) y.val,
   x.exp + y.exp⟩

def mulZ (c : ZOmega) (x : Amp) : Amp :=
  ⟨c * x.val, x.exp⟩

/-- Multiply by 1/√2 = (ω - ω³) / 2. -/
def mulInvSqrt2 (x : Amp) : Amp :=
  ⟨ZOmega.sqrt2 * x.val, x.exp + 1⟩

private theorem pow2_mul_pow2 (a b : Nat) :
    (2 ^ (a + b) : Int) = (2 ^ a : Int) * (2 ^ b : Int) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem pow2_rearrange_l (a b c : Nat) :
    (2 ^ (a + b) : Int) * (2 ^ c : Int) = ((2 ^ b : Int) * (2 ^ c : Int)) * (2 ^ a : Int) := by
  rw [pow2_mul_pow2]
  ac_rfl

private theorem pow2_rearrange_r (a b c : Nat) :
    (2 ^ (a + b) : Int) * (2 ^ c : Int) = ((2 ^ a : Int) * (2 ^ c : Int)) * (2 ^ b : Int) := by
  rw [pow2_mul_pow2]
  ac_rfl

theorem add_congr {x1 x2 y1 y2 : Amp} (hx : x1 ≈ x2) (hy : y1 ≈ y2) :
    add x1 y1 ≈ add x2 y2 := by
  unfold equiv add at *
  simp only [ZOmega.scaleInt_add, ZOmega.scaleInt_scaleInt]
  have h1 : ZOmega.scaleInt ((2 ^ (x2.exp + y2.exp) : Int) * (2 ^ y1.exp : Int)) x1.val =
            ZOmega.scaleInt ((2 ^ (x1.exp + y1.exp) : Int) * (2 ^ y2.exp : Int)) x2.val := by
    rw [pow2_rearrange_l x2.exp y2.exp y1.exp,
        pow2_rearrange_l x1.exp y1.exp y2.exp,
        Int.mul_comm (2 ^ y1.exp : Int) (2 ^ y2.exp : Int),
        ← ZOmega.scaleInt_scaleInt, hx, ZOmega.scaleInt_scaleInt]
  have h2 : ZOmega.scaleInt ((2 ^ (x2.exp + y2.exp) : Int) * (2 ^ x1.exp : Int)) y1.val =
            ZOmega.scaleInt ((2 ^ (x1.exp + y1.exp) : Int) * (2 ^ x2.exp : Int)) y2.val := by
    rw [pow2_rearrange_r x2.exp y2.exp x1.exp,
        pow2_rearrange_r x1.exp y1.exp x2.exp,
        Int.mul_comm (2 ^ x1.exp : Int) (2 ^ x2.exp : Int),
        ← ZOmega.scaleInt_scaleInt, hy, ZOmega.scaleInt_scaleInt]
  rw [h1, h2]

theorem sub_congr {x1 x2 y1 y2 : Amp} (hx : x1 ≈ x2) (hy : y1 ≈ y2) :
    sub x1 y1 ≈ sub x2 y2 := by
  unfold equiv sub at *
  simp only [ZOmega.scaleInt_sub, ZOmega.scaleInt_scaleInt]
  have h1 : ZOmega.scaleInt ((2 ^ (x2.exp + y2.exp) : Int) * (2 ^ y1.exp : Int)) x1.val =
            ZOmega.scaleInt ((2 ^ (x1.exp + y1.exp) : Int) * (2 ^ y2.exp : Int)) x2.val := by
    rw [pow2_rearrange_l x2.exp y2.exp y1.exp,
        pow2_rearrange_l x1.exp y1.exp y2.exp,
        Int.mul_comm (2 ^ y1.exp : Int) (2 ^ y2.exp : Int),
        ← ZOmega.scaleInt_scaleInt, hx, ZOmega.scaleInt_scaleInt]
  have h2 : ZOmega.scaleInt ((2 ^ (x2.exp + y2.exp) : Int) * (2 ^ x1.exp : Int)) y1.val =
            ZOmega.scaleInt ((2 ^ (x1.exp + y1.exp) : Int) * (2 ^ x2.exp : Int)) y2.val := by
    rw [pow2_rearrange_r x2.exp y2.exp x1.exp,
        pow2_rearrange_r x1.exp y1.exp x2.exp,
        Int.mul_comm (2 ^ x1.exp : Int) (2 ^ x2.exp : Int),
        ← ZOmega.scaleInt_scaleInt, hy, ZOmega.scaleInt_scaleInt]
  rw [h1, h2]

theorem mulZ_congr (c : ZOmega) {x y : Amp} (h : x ≈ y) : mulZ c x ≈ mulZ c y := by
  unfold equiv mulZ at *
  rw [ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right, h]

theorem mulInvSqrt2_congr {x y : Amp} (h : x ≈ y) : mulInvSqrt2 x ≈ mulInvSqrt2 y := by
  unfold equiv mulInvSqrt2 at *
  dsimp only
  rw [Int.pow_succ, Int.pow_succ, Int.mul_comm (2 ^ y.exp : Int) 2, Int.mul_comm (2 ^ x.exp : Int) 2,
      ← ZOmega.scaleInt_scaleInt, ← ZOmega.scaleInt_scaleInt,
      ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right,
      ZOmega.scaleInt_mul_right, ZOmega.scaleInt_mul_right, h]

theorem mulZ_mulZ (c1 c2 : ZOmega) (x : Amp) :
    mulZ c1 (mulZ c2 x) ≈ mulZ (c1 * c2) x := by
  unfold equiv mulZ
  rw [ZOmega.mul_assoc]

theorem mulZ_one (x : Amp) : mulZ ZOmega.one x ≈ x := by
  unfold equiv mulZ
  rw [ZOmega.one_mul]

private theorem hadamard_exp_id (a b : Nat) :
    (2 ^ a : Int) * (2 ^ (a + b + 1) : Int) * 4 * (2 ^ b : Int) =
    (2 ^ (a + b + 1 + (a + b + 1) + 1) : Int) := by
  have h1 : (2 ^ (a + b + 1 + (a + b + 1) + 1) : Int) =
            (2 ^ (a + b + 1) : Int) * ((2 ^ (a + b + 1) : Int) * 2) := by
    rw [Int.pow_succ, pow2_mul_pow2, Int.mul_assoc]
  have h2 : (2 ^ (a + b + 1) : Int) * 2 = 4 * ((2 ^ a : Int) * (2 ^ b : Int)) := by
    rw [Int.pow_succ, pow2_mul_pow2]
    have : (2 : Int) * 2 = 4 := rfl
    calc ((2 ^ a : Int) * (2 ^ b : Int)) * 2 * 2
        = ((2 ^ a : Int) * (2 ^ b : Int)) * (2 * 2) := by rw [Int.mul_assoc]
      _ = 4 * ((2 ^ a : Int) * (2 ^ b : Int)) := by rw [this, Int.mul_comm]
  rw [h1, h2]
  ac_rfl

/-- Exact Hadamard involution identity (plus branch):
    (1/√2) * ((1/√2)(u + v) + (1/√2)(u - v)) ≈ u. -/
theorem hadamard_involution_plus (u v : Amp) :
    mulInvSqrt2 (add (mulInvSqrt2 (add u v)) (mulInvSqrt2 (sub u v))) ≈ u := by
  unfold equiv mulInvSqrt2 add sub
  dsimp only
  rw [← ZOmega.scaleInt_add, ← ZOmega.scaleInt_mul_right, ZOmega.hadamard_pair_plus,
      ZOmega.scaleInt_scaleInt, ZOmega.scaleInt_scaleInt, ZOmega.scaleInt_scaleInt]
  rw [hadamard_exp_id u.exp v.exp]

/-- Exact Hadamard involution identity (minus branch):
    (1/√2) * ((1/√2)(u + v) - (1/√2)(u - v)) ≈ v. -/
theorem hadamard_involution_minus (u v : Amp) :
    mulInvSqrt2 (sub (mulInvSqrt2 (add u v)) (mulInvSqrt2 (sub u v))) ≈ v := by
  unfold equiv mulInvSqrt2 add sub
  dsimp only
  rw [← ZOmega.scaleInt_sub, ← ZOmega.scaleInt_mul_right, ZOmega.hadamard_pair_minus,
      ZOmega.scaleInt_scaleInt, ZOmega.scaleInt_scaleInt, ZOmega.scaleInt_scaleInt]
  have h := hadamard_exp_id v.exp u.exp
  have hcomm : v.exp + u.exp = u.exp + v.exp := Nat.add_comm v.exp u.exp
  rw [hcomm] at h
  rw [h]

theorem add_comm (x y : Amp) : add x y ≈ add y x := by
  unfold equiv add
  dsimp only
  rw [Nat.add_comm x.exp y.exp, ZOmega.add_comm]

theorem sub_swap_neg (x y : Amp) : sub x y ≈ mulZ ZOmega.negOne (sub y x) := by
  unfold equiv sub mulZ
  dsimp only
  rw [Nat.add_comm x.exp y.exp]
  congr 1
  rw [ZOmega.negOne_mul]
  cases x.val; cases y.val
  simp only [ZOmega.sub_def, ZOmega.sub, ZOmega.neg_def, ZOmega.neg, ZOmega.scaleInt, ZOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Amp
end QuantumJIT
