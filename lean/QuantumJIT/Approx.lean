/-!
  QuantumJIT.Approx: Rational Error-Budget Bookkeeping Over an ABSTRACT Metric.

  No Mathlib, no `sorry`, no floating point.

  SCOPE — what is assumed and what is proved:
  * `ErrBound` is a non-negative rational with `add`, `scale`, `sumList` and an order
    `≤ₑ`; its order and monotonicity lemmas are proved.
  * `UnitaryMetric U` is a STRUCTURE whose fields are the properties one expects of
    "‖U − V‖ ≤ ε" for an operator norm on unitaries: reflexivity, symmetry, monotonicity,
    the triangle inequality, and left/right invariance under composition.  These are
    ASSUMPTIONS (structure fields), not theorems.  No instance for an actual matrix norm
    is constructed anywhere in the library, and the trivial relation
    `fun _ _ _ => True` satisfies every field.
  * Given such a structure, `unitary_comp_approx` and `pairwise_approx_budget` derive the
    standard telescoping bound: replacing `N` factors with per-factor errors `εᵢ` costs
    at most `∑ εᵢ`.  `exact_rewrite_zero_cost` says that an equality costs 0.
  * `gridsynth_100k_budget_ok` is the rational inequality `100000 · 10⁻¹⁰ ≤ 10⁻⁵`.

  This module is therefore the arithmetic layer of an error budget.  Connecting it to a
  real compiler needs (a) an instance of `UnitaryMetric` for the operator norm and
  (b) verified per-gate synthesis bounds.  Neither is in the library.
-/

namespace QuantumJIT.Approx

/-- Exact non-negative rational error bound `num / den` (with `den > 0`). -/
structure ErrBound where
  num : Nat
  den : Nat
  hden : den > 0
  deriving Repr

namespace ErrBound

def zero : ErrBound := ⟨0, 1, by decide⟩

def add (a b : ErrBound) : ErrBound :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def scale (k : Nat) (a : ErrBound) : ErrBound :=
  ⟨k * a.num, a.den, a.hden⟩

/-- Exact comparison `a ≤ b` as cross-multiplied `Nat` inequality (no floats!). -/
def le (a b : ErrBound) : Prop :=
  a.num * b.den ≤ b.num * a.den

infix:50 " ≤ₑ " => le
infixl:65 " +ₑ " => add

instance (a b : ErrBound) : Decidable (a ≤ₑ b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

theorem le_refl (a : ErrBound) : a ≤ₑ a := Nat.le_refl _

theorem le_trans {a b c : ErrBound} (hab : a ≤ₑ b) (hbc : b ≤ₑ c) : a ≤ₑ c := by
  unfold le at *
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den hbc
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have h3 : a.num * b.den * c.den ≤ c.num * b.den * a.den :=
    Nat.le_trans h1 (hmid ▸ h2)
  have hl : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
  have hr : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  rw [hl, hr] at h3
  exact Nat.le_of_mul_le_mul_right h3 b.hden

theorem zero_add_le (a : ErrBound) : (zero +ₑ a) ≤ₑ a := by
  unfold le add zero
  simp

theorem add_zero_le (a : ErrBound) : (a +ₑ zero) ≤ₑ a := by
  unfold le add zero
  simp

theorem add_le_add {a1 a2 b1 b2 : ErrBound} (ha : a1 ≤ₑ a2) (hb : b1 ≤ₑ b2) :
    (a1 +ₑ b1) ≤ₑ (a2 +ₑ b2) := by
  unfold le add at *
  have h1 : a1.num * b1.den * (a2.den * b2.den) ≤ a2.num * b2.den * (a1.den * b1.den) := by
    have t := Nat.mul_le_mul_right (b1.den * b2.den) ha
    have hl : a1.num * a2.den * (b1.den * b2.den) = a1.num * b1.den * (a2.den * b2.den) := by
      ac_rfl
    have hr : a2.num * a1.den * (b1.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
      ac_rfl
    rw [← hl, ← hr]
    exact t
  have h2 : b1.num * a1.den * (a2.den * b2.den) ≤ b2.num * a2.den * (a1.den * b1.den) := by
    have t := Nat.mul_le_mul_right (a1.den * a2.den) hb
    have hl : b1.num * b2.den * (a1.den * a2.den) = b1.num * a1.den * (a2.den * b2.den) := by
      ac_rfl
    have hr : b2.num * b1.den * (a1.den * a2.den) = b2.num * a2.den * (a1.den * b1.den) := by
      ac_rfl
    rw [← hl, ← hr]
    exact t
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h1 h2

/-- Sum of a list of per-gate rational error bounds. -/
def sumList : List ErrBound → ErrBound
  | [] => zero
  | e :: es => e +ₑ sumList es

/-- Exact rational bound `1 / 10^k` (e.g., Gridsynth target precision `10⁻¹⁰`). -/
def invPow10 (k : Nat) : ErrBound :=
  ⟨1, 10 ^ k, Nat.pow_pos (by decide : 10 > 0)⟩

theorem scale_eq_sum_replicate (k : Nat) (e : ErrBound) :
    sumList (List.replicate k e) ≤ₑ scale k e := by
  induction k with
  | zero =>
    unfold sumList scale zero le
    simp
  | succ k ih =>
    simp only [List.replicate_succ, sumList]
    have hstep : (e +ₑ sumList (List.replicate k e)) ≤ₑ (e +ₑ scale k e) :=
      add_le_add (le_refl e) ih
    have hmerge : (e +ₑ scale k e) ≤ₑ scale (k + 1) e := by
      unfold le add scale
      have : (e.num * e.den + k * e.num * e.den) * e.den =
             (k + 1) * e.num * (e.den * e.den) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc (k * e.num),
            Nat.add_comm, ← Nat.add_mul]
      exact Nat.le_of_eq this
    exact le_trans hstep hmerge

end ErrBound

/-- Abstract Unitary Metric Space: captures any `n`-qubit unitary group with a
    unitarily-invariant operator norm `dist U V ≤ ε` (e.g., spectral/diamond norm). -/
structure UnitaryMetric (U : Type) where
  id     : U
  comp   : U → U → U
  distLe : U → U → ErrBound → Prop
  refl   : ∀ u, distLe u u ErrBound.zero
  symm   : ∀ u v ε, distLe u v ε → distLe v u ε
  mono   : ∀ u v ε₁ ε₂, distLe u v ε₁ → (ε₁ ≤ₑ ε₂) → distLe u v ε₂
  tri    : ∀ u v w ε₁ ε₂, distLe u v ε₁ → distLe v w ε₂ → distLe u w (ε₁ +ₑ ε₂)
  -- Unitary invariance of spectral/diamond norm: `‖W·U - W·V‖ = ‖U - V‖` and `‖U·W - V·W‖ = ‖U - V‖`
  leftInv  : ∀ w u v ε, distLe u v ε → distLe (comp w u) (comp w v) ε
  rightInv : ∀ w u v ε, distLe u v ε → distLe (comp u w) (comp v w) ε

/-- **Fundamental Submultiplicativity Theorem for Unitary Compilation:**
    If `U₁ ≈[ε₁] V₁` and `U₂ ≈[ε₂] V₂`, then their composition satisfies
    `U₂·U₁ ≈[ε₁ + ε₂] V₂·V₁`. Errors accumulate strictly *additively* (never exponentially!). -/
theorem unitary_comp_approx {U : Type} (M : UnitaryMetric U)
    {u1 v1 u2 v2 : U} {ε1 ε2 : ErrBound}
    (h1 : M.distLe u1 v1 ε1) (h2 : M.distLe u2 v2 ε2) :
    M.distLe (M.comp u2 u1) (M.comp v2 v1) (ε1 +ₑ ε2) := by
  have hA : M.distLe (M.comp u2 u1) (M.comp u2 v1) ε1 := M.leftInv u2 u1 v1 ε1 h1
  have hB : M.distLe (M.comp u2 v1) (M.comp v2 v1) ε2 := M.rightInv v1 u2 v2 ε2 h2
  exact M.tri _ _ _ _ _ hA hB

/-- Exact symbolic rewrites (`ε = 0`, such as `QuantumJIT.Circuit` bridges & cancellations)
    compose with approximate gates at ZERO extra error budget! -/
theorem exact_rewrite_zero_cost {U : Type} (M : UnitaryMetric U)
    {u v w : U} {ε : ErrBound}
    (hExact : M.distLe u v ErrBound.zero) (hApprox : M.distLe v w ε) :
    M.distLe u w ε :=
  M.mono u w (ErrBound.zero +ₑ ε) ε (M.tri u v w _ _ hExact hApprox) (ErrBound.zero_add_le ε)

/-- Compose a list of unitary layers left-to-right. -/
def compList {U : Type} (M : UnitaryMetric U) : List U → U
  | [] => M.id
  | g :: gs => M.comp (compList M gs) g

/-- Pairwise approximate-compilation witness across an arbitrary `N`-gate circuit. -/
inductive PairwiseApprox {U : Type} (M : UnitaryMetric U) :
    List U → List U → List ErrBound → Prop
  | nil : PairwiseApprox M [] [] []
  | cons {u v : U} {us vs : List U} {ε : ErrBound} {εs : List ErrBound}
      (hHead : M.distLe u v ε)
      (hTail : PairwiseApprox M us vs εs) :
      PairwiseApprox M (u :: us) (v :: vs) (ε :: εs)

/-- **N-Gate Approximate Synthesis Budget Theorem:**
    Compiling an arbitrary sequence of `N` continuous rotations (e.g., `N = 100,000`
    Gridsynth `RZ(θ)` decompositions) with per-gate error bounds `ε₁, ..., ε_N`
    guarantees total unitary error `≤ ∑ᵢ εᵢ`! -/
theorem pairwise_approx_budget {U : Type} (M : UnitaryMetric U) :
    ∀ {us vs : List U} {εs : List ErrBound},
      PairwiseApprox M us vs εs →
      M.distLe (compList M us) (compList M vs) (ErrBound.sumList εs)
  | [], [], [], .nil => M.refl M.id
  | u :: us, v :: vs, ε :: εs, .cons hHead hTail => by
    simp only [compList, ErrBound.sumList]
    exact unitary_comp_approx M hHead (pairwise_approx_budget M hTail)

/-- **Concrete Fault-Tolerant Budget Certificate (`100,000` Gridsynth `RZ(θ)` gates):**
    The rational inequality `100000 · 10⁻¹⁰ ≤ 10⁻⁵`.  Read as: IF each of 100,000 rotations
    is synthesised to within `10⁻¹⁰` in a metric satisfying `UnitaryMetric`, the sum bound
    is within `10⁻⁵`.  Nothing here synthesises or measures any rotation. -/
theorem gridsynth_100k_budget_ok :
    ErrBound.scale 100000 (ErrBound.invPow10 10) ≤ₑ ErrBound.invPow10 5 := by
  decide

end QuantumJIT.Approx
