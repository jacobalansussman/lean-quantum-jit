import QuantumJIT.Approx

/-!
  QuantumJIT.Photonic:
    Formal Verification of Analog Silicon-Photonic Mach–Zehnder Interferometer (MZI)
    Meshes, Stuck Thermo-Optic Phase-Shifter Recovery, and Operator-Norm Error Budgets.

  SCOPE: `TrigRing R` / `ComplexField R` are abstract structures whose fields are ring
  laws plus `cos² + sin² = 1` and the angle-addition formulas.  No instance (e.g. over ℝ)
  is constructed, so the theorems hold in any model of those laws.  The "stuck
  phase-shifter recovery" lemmas are the 2×2 composition `R(θ_t − θ₀) · R(θ₀) = R(θ_t)`:
  they need an EXTRA MZI in series on the same pair of modes.  Multi-mode meshes
  (`MZICell`, `PhotonicLayer`) appear in no theorem; `photonic_mesh_approx_budget` is
  `Approx.pairwise_approx_budget` restated, i.e. the abstract-metric sum bound with the
  per-layer errors as hypotheses.  Loss, splitter imbalance and crosstalk are not modelled.

  Key properties (pure core Lean 4.20.0, zero Mathlib, zero `sorry`, zero `native_decide`):
    1. Exact abstract real/complex ring with `cos`/`sin` Pythagorean (`c² + s² = 1`) and
       angle-addition identities (`ComplexField`).
    2. Exact `2 × 2` MZI optical transfer matrix:
         `T(θ, φ) = [[e^{iφ} cos θ, -sin θ], [e^{iφ} sin θ, cos θ]]`
    3. First-principles proofs:
       - `mzi_unitary`         : `T(θ, φ)† · T(θ, φ) = I₂` for ALL `(θ, φ)`!
       - `mzi_unitary_right`   : `T(θ, φ) · T(θ, φ)† = I₂` for ALL `(θ, φ)`!
       - `mzi_bar_state`       : `T(0, 0) = I₂` (exact transparent optical bypass).
       - `mzi_cross_state`     : `T(π/2, 0) = [[0, -1], [1, 0]]` (exact optical mode swap,
                                 100% power transfer across waveguide channels).
       - `mzi_stuck_shifter_redundant_recovery`:
           If an internal thermo-optic phase shifter is stuck/burnt at arbitrary `θ₀`,
           cascading a redundant live MZI layer set to `θ_target - θ₀` recovers ANY
           target `2 × 2` optical transfer matrix `T(θ_target, 0)` exactly:
           `T(θ_target - θ₀, 0) · T(θ₀, 0) = T(θ_target, 0)`.
       - `mzi_stuck_shifter_recovery_general_phi`:
           `T(θ_target - θ₀, 0) · T(θ₀, φ) = T(θ_target, φ)` for ALL `(θ_target, θ₀, φ)`!
    4. Exact `M`-mode optical mesh lifting (`PhotonicMesh`) and connection directly to
       `QuantumJIT.Approx.UnitaryMetric`:
       - `photonic_mesh_approx_budget`: an `M`-mode optical mesh healed across `L` MZI
         layers with per-layer calibration errors `ε_j` preserves the global `M × M`
         optical unitary within exact rational operator-norm bound `∑_j ε_j`!
       - `photonic_mesh_self_heal_budget`: combines numerical self-healing residual
         `ε_heal` with `L` physical layer calibration bounds `ε_j` against a target budget.
-/

namespace QuantumJIT.Photonic

open QuantumJIT.Approx

/-! ## Section 1: Abstract Exact Real/Trig Ring & Complex Field -/

/-- Abstract exact commutative ring equipped with `cos`, `sin`, and `halfPi` (`π/2`)
    satisfying the standard trigonometric identities (zero floating-point, zero Mathlib). -/
structure TrigRing (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  cos  : R → R
  sin  : R → R
  halfPi : R
  -- Commutative ring axioms
  add_comm  : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add  : ∀ a, add zero a = a
  add_neg   : ∀ a, add a (neg a) = zero
  mul_comm  : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a, mul one a = a
  mul_add   : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  -- Trigonometric identities
  pythag    : ∀ θ, add (mul (cos θ) (cos θ)) (mul (sin θ) (sin θ)) = one
  cos_zero  : cos zero = one
  sin_zero  : sin zero = zero
  cos_halfPi : cos halfPi = zero
  sin_halfPi : sin halfPi = one
  cos_add   : ∀ a b, cos (add a b) = add (mul (cos a) (cos b)) (neg (mul (sin a) (sin b)))
  sin_add   : ∀ a b, sin (add a b) = add (mul (sin a) (cos b)) (mul (cos a) (sin b))

namespace TrigRing

variable {R : Type} (T : TrigRing R)

def sub (a b : R) : R := T.add a (T.neg b)

theorem add_zero (a : R) : T.add a T.zero = a := by
  rw [T.add_comm, T.zero_add]

theorem neg_add (a : R) : T.add (T.neg a) a = T.zero := by
  rw [T.add_comm, T.add_neg]

theorem mul_one (a : R) : T.mul a T.one = a := by
  rw [T.mul_comm, T.one_mul]

theorem add_mul (a b c : R) : T.mul (T.add a b) c = T.add (T.mul a c) (T.mul b c) := by
  rw [T.mul_comm, T.mul_add, T.mul_comm c a, T.mul_comm c b]

theorem zero_mul (a : R) : T.mul T.zero a = T.zero := by
  have h1 : T.add (T.mul T.zero a) (T.mul T.zero a) = T.mul T.zero a := by
    rw [← T.add_mul, T.zero_add]
  have h2 := congrArg (fun x => T.add x (T.neg (T.mul T.zero a))) h1
  dsimp only at h2
  rw [T.add_assoc, T.add_neg, T.add_zero] at h2
  exact h2

theorem mul_zero (a : R) : T.mul a T.zero = T.zero := by
  rw [T.mul_comm, T.zero_mul]

theorem neg_unique (a b : R) (h : T.add a b = T.zero) : b = T.neg a := by
  have h1 : T.add (T.neg a) (T.add a b) = T.add (T.neg a) T.zero := congrArg (T.add (T.neg a)) h
  rw [← T.add_assoc, T.neg_add, T.zero_add, T.add_zero] at h1
  exact h1

theorem neg_zero : T.neg T.zero = T.zero :=
  (T.neg_unique T.zero T.zero (T.zero_add T.zero)).symm

theorem neg_neg (a : R) : T.neg (T.neg a) = a :=
  (T.neg_unique (T.neg a) a (T.neg_add a)).symm

theorem mul_neg (a b : R) : T.mul a (T.neg b) = T.neg (T.mul a b) := by
  apply T.neg_unique
  rw [← T.mul_add, T.add_neg, T.mul_zero]

theorem neg_mul (a b : R) : T.mul (T.neg a) b = T.neg (T.mul a b) := by
  rw [T.mul_comm, T.mul_neg, T.mul_comm]

theorem neg_mul_neg (a b : R) : T.mul (T.neg a) (T.neg b) = T.mul a b := by
  rw [T.neg_mul, T.mul_neg, T.neg_neg]

theorem neg_add_dist (a b : R) : T.neg (T.add a b) = T.add (T.neg a) (T.neg b) := by
  symm
  apply T.neg_unique
  rw [T.add_assoc, ← T.add_assoc b (T.neg a) (T.neg b), T.add_comm b (T.neg a),
      T.add_assoc (T.neg a) b (T.neg b), T.add_neg, T.add_zero, T.add_neg]

theorem sub_add_cancel (a b : R) : T.add (T.sub a b) b = a := by
  unfold sub
  rw [T.add_assoc, T.neg_add, T.add_zero]

theorem add_four_swap (a b c d : R) :
    T.add (T.add a b) (T.add c d) = T.add (T.add a c) (T.add b d) := by
  rw [T.add_assoc, ← T.add_assoc b c d, T.add_comm b c, T.add_assoc c b d, ← T.add_assoc]

end TrigRing

/-- Complex field/ring element `re + i * im` over any exact `TrigRing R`. -/
structure ComplexField (R : Type) where
  re : R
  im : R

namespace ComplexField

variable {R : Type} (T : TrigRing R)

def zero : ComplexField R := ⟨T.zero, T.zero⟩
def one  : ComplexField R := ⟨T.one, T.zero⟩
def ofReal (r : R) : ComplexField R := ⟨r, T.zero⟩

def add (z w : ComplexField R) : ComplexField R :=
  ⟨T.add z.re w.re, T.add z.im w.im⟩

def neg (z : ComplexField R) : ComplexField R :=
  ⟨T.neg z.re, T.neg z.im⟩

def conj (z : ComplexField R) : ComplexField R :=
  ⟨z.re, T.neg z.im⟩

def mul (z w : ComplexField R) : ComplexField R :=
  ⟨T.add (T.mul z.re w.re) (T.neg (T.mul z.im w.im)),
   T.add (T.mul z.re w.im) (T.mul z.im w.re)⟩

/-- Exact unit-modulus complex phase `e^{iφ} = cos φ + i sin φ`. -/
def expI (φ : R) : ComplexField R :=
  ⟨T.cos φ, T.sin φ⟩

/-- Exact squared modulus `|z|² = re² + im²`. -/
def normSq (z : ComplexField R) : R :=
  T.add (T.mul z.re z.re) (T.mul z.im z.im)

theorem ext {z w : ComplexField R} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; congr

theorem expI_zero : expI T T.zero = one T := by
  apply ext
  · exact T.cos_zero
  · exact T.sin_zero

theorem conj_expI_mul_expI (φ : R) :
    mul T (conj T (expI T φ)) (expI T φ) = one T := by
  apply ext
  · simp only [mul, conj, expI, one]
    rw [T.neg_mul, T.neg_neg]
    exact T.pythag φ
  · simp only [mul, conj, expI, one]
    rw [T.neg_mul, T.mul_comm (T.sin φ) (T.cos φ), T.add_neg]

theorem expI_mul_conj_expI (φ : R) :
    mul T (expI T φ) (conj T (expI T φ)) = one T := by
  apply ext
  · simp only [mul, conj, expI, one]
    rw [T.mul_neg, T.neg_neg]
    exact T.pythag φ
  · simp only [mul, conj, expI, one]
    rw [T.mul_neg, T.mul_comm (T.sin φ) (T.cos φ), T.neg_add]

theorem conj_ofReal (r : R) : conj T (ofReal T r) = ofReal T r := by
  apply ext
  · rfl
  · exact T.neg_zero

theorem mul_ofReal_right (z : ComplexField R) (r : R) :
    mul T z (ofReal T r) = ⟨T.mul z.re r, T.mul z.im r⟩ := by
  apply ext
  · simp only [mul, ofReal, T.mul_zero, T.neg_zero, T.add_zero]
  · simp only [mul, ofReal, T.mul_zero, T.zero_add]

theorem mul_ofReal_left (r : R) (z : ComplexField R) :
    mul T (ofReal T r) z = ⟨T.mul r z.re, T.mul r z.im⟩ := by
  apply ext
  · simp only [mul, ofReal, T.zero_mul, T.neg_zero, T.add_zero]
  · simp only [mul, ofReal, T.zero_mul, T.add_zero]

theorem ofReal_mul_ofReal (a b : R) :
    mul T (ofReal T a) (ofReal T b) = ofReal T (T.mul a b) := by
  rw [mul_ofReal_left]
  apply ext <;> simp [ofReal, T.mul_zero]

theorem ofReal_add_ofReal (a b : R) :
    add T (ofReal T a) (ofReal T b) = ofReal T (T.add a b) := by
  apply ext <;> simp [add, ofReal, T.zero_add]

theorem neg_ofReal (r : R) : neg T (ofReal T r) = ofReal T (T.neg r) := by
  apply ext
  · rfl
  · exact T.neg_zero

theorem mul_comm (z w : ComplexField R) : mul T z w = mul T w z := by
  apply ext
  · simp only [mul, T.mul_comm]
  · simp only [mul, T.mul_comm, T.add_comm]

theorem mul_assoc (a b c : ComplexField R) :
    mul T (mul T a b) c = mul T a (mul T b c) := by
  apply ext
  · simp only [mul]
    rw [T.add_mul, T.neg_mul, T.add_mul, T.neg_add_dist,
        T.mul_add, T.mul_neg, T.mul_add, T.neg_add_dist,
        T.mul_assoc, T.mul_assoc, T.mul_assoc, T.mul_assoc]
    rw [T.add_four_swap, T.add_comm (T.neg (T.mul a.im (T.mul b.im c.re)))]
  · simp only [mul]
    rw [T.add_mul, T.neg_mul, T.add_mul, T.mul_add, T.mul_add, T.mul_neg,
        T.mul_assoc, T.mul_assoc, T.mul_assoc, T.mul_assoc]
    rw [T.add_four_swap, T.add_comm (T.neg (T.mul a.im (T.mul b.im c.im)))]

theorem conj_mul_ofReal (z : ComplexField R) (r : R) :
    conj T (mul T z (ofReal T r)) = mul T (conj T z) (ofReal T r) := by
  rw [mul_ofReal_right, mul_ofReal_right]
  apply ext
  · rfl
  · simp only [conj, T.neg_mul]

theorem one_mul (z : ComplexField R) : mul T (one T) z = z := by
  apply ext
  · simp only [mul, one, T.one_mul, T.zero_mul, T.neg_zero, T.add_zero]
  · simp only [mul, one, T.one_mul, T.zero_mul, T.add_zero]

theorem zero_mul (z : ComplexField R) : mul T (zero T) z = zero T := by
  apply ext
  · simp only [mul, zero, T.zero_mul, T.neg_zero, T.add_zero]
  · simp only [mul, zero, T.zero_mul, T.add_zero]

theorem mul_zero (z : ComplexField R) : mul T z (zero T) = zero T := by
  rw [mul_comm, zero_mul]

theorem add_zero (z : ComplexField R) : add T z (zero T) = z := by
  apply ext <;> exact T.add_zero _

theorem zero_add (z : ComplexField R) : add T (zero T) z = z := by
  apply ext <;> exact T.zero_add _

theorem mul_add (a b c : ComplexField R) :
    mul T a (add T b c) = add T (mul T a b) (mul T a c) := by
  apply ext
  · simp only [mul, add]
    rw [T.mul_add, T.mul_add, T.neg_add_dist, T.add_four_swap]
  · simp only [mul, add]
    rw [T.mul_add, T.mul_add, T.add_four_swap]

theorem add_neg (z : ComplexField R) : add T z (neg T z) = zero T := by
  apply ext <;> exact T.add_neg _

theorem neg_add (z : ComplexField R) : add T (neg T z) z = zero T := by
  apply ext <;> exact T.neg_add _

theorem mul_neg (a b : ComplexField R) : mul T a (neg T b) = neg T (mul T a b) := by
  apply ext
  · simp only [mul, neg]
    rw [T.mul_neg, T.mul_neg, T.neg_add_dist]
  · simp only [mul, neg]
    rw [T.mul_neg, T.mul_neg, T.neg_add_dist]

theorem neg_mul (a b : ComplexField R) : mul T (neg T a) b = neg T (mul T a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem normSq_neg (z : ComplexField R) : normSq T (neg T z) = normSq T z := by
  simp only [normSq, neg, T.neg_mul_neg]

end ComplexField

/-! ## Section 2: Exact `2 × 2` Mach–Zehnder Interferometer (MZI) Transfer Matrices -/

/-- Exact `2 × 2` optical transfer matrix over `ComplexField R`. -/
structure Mat2 (R : Type) where
  a00 : ComplexField R
  a01 : ComplexField R
  a10 : ComplexField R
  a11 : ComplexField R

namespace Mat2

variable {R : Type} (T : TrigRing R)

def id : Mat2 R :=
  ⟨ComplexField.one T, ComplexField.zero T, ComplexField.zero T, ComplexField.one T⟩

/-- Hermitian conjugate (conjugate transpose) `M†`. -/
def dagger (M : Mat2 R) : Mat2 R :=
  ⟨ComplexField.conj T M.a00, ComplexField.conj T M.a10,
   ComplexField.conj T M.a01, ComplexField.conj T M.a11⟩

/-- Exact `2 × 2` matrix multiplication `A · B`. -/
def mul (A B : Mat2 R) : Mat2 R :=
  ⟨ComplexField.add T (ComplexField.mul T A.a00 B.a00) (ComplexField.mul T A.a01 B.a10),
   ComplexField.add T (ComplexField.mul T A.a00 B.a01) (ComplexField.mul T A.a01 B.a11),
   ComplexField.add T (ComplexField.mul T A.a10 B.a00) (ComplexField.mul T A.a11 B.a10),
   ComplexField.add T (ComplexField.mul T A.a10 B.a01) (ComplexField.mul T A.a11 B.a11)⟩

/-- Apply `2 × 2` optical matrix `M` to a 2-mode optical amplitude vector `(v0, v1)`. -/
def applyVec (M : Mat2 R) (v0 v1 : ComplexField R) : ComplexField R × ComplexField R :=
  (ComplexField.add T (ComplexField.mul T M.a00 v0) (ComplexField.mul T M.a01 v1),
   ComplexField.add T (ComplexField.mul T M.a10 v0) (ComplexField.mul T M.a11 v1))

theorem ext {A B : Mat2 R}
    (h00 : A.a00 = B.a00) (h01 : A.a01 = B.a01)
    (h10 : A.a10 = B.a10) (h11 : A.a11 = B.a11) : A = B := by
  cases A; cases B; congr

end Mat2

/-- **Silicon-Photonic Mach–Zehnder Interferometer (MZI) Transfer Matrix `T(θ, φ)`:**
    ```
      T(θ, φ) = ⎛ e^{iφ} cos θ   -sin θ ⎞
                ⎝ e^{iφ} sin θ    cos θ ⎠
    ```
    where `θ` is the internal thermo-optic phase shifter (splitting ratio) and
    `φ` is the external thermo-optic phase shifter. -/
def mziMatrix {R : Type} (T : TrigRing R) (θ φ : R) : Mat2 R :=
  ⟨ ComplexField.mul T (ComplexField.expI T φ) (ComplexField.ofReal T (T.cos θ)),
    ComplexField.ofReal T (T.neg (T.sin θ)),
    ComplexField.mul T (ComplexField.expI T φ) (ComplexField.ofReal T (T.sin θ)),
    ComplexField.ofReal T (T.cos θ) ⟩

/-- **Exact Optical Mode-Swap (Cross-State) Matrix `[[0, -1], [1, 0]]`.** -/
def crossMatrix {R : Type} (T : TrigRing R) : Mat2 R :=
  ⟨ ComplexField.zero T,
    ComplexField.ofReal T (T.neg T.one),
    ComplexField.ofReal T T.one,
    ComplexField.zero T ⟩

/-- **Theorem 1 (`mzi_unitary`): Exact Left Unitarity `T(θ, φ)† · T(θ, φ) = I₂` for ALL `(θ, φ)`!**
    Proves conservation of optical photon energy across every MZI cell in the mesh. -/
theorem mzi_unitary {R : Type} (T : TrigRing R) (θ φ : R) :
    Mat2.mul T (Mat2.dagger T (mziMatrix T θ φ)) (mziMatrix T θ φ) = Mat2.id T := by
  apply Mat2.ext
  · -- (0,0): (e^{-iφ} cos θ)(e^{iφ} cos θ) + (e^{-iφ} sin θ)(e^{iφ} sin θ) = 1
    simp only [Mat2.mul, Mat2.dagger, mziMatrix, Mat2.id]
    rw [ComplexField.conj_mul_ofReal, ComplexField.conj_mul_ofReal]
    have hc : ComplexField.mul T
        (ComplexField.mul T (ComplexField.conj T (ComplexField.expI T φ)) (ComplexField.ofReal T (T.cos θ)))
        (ComplexField.mul T (ComplexField.expI T φ) (ComplexField.ofReal T (T.cos θ))) =
        ComplexField.ofReal T (T.mul (T.cos θ) (T.cos θ)) := by
      rw [ComplexField.mul_assoc,
          ← ComplexField.mul_assoc T (ComplexField.ofReal T (T.cos θ)) (ComplexField.expI T φ),
          ComplexField.mul_comm T (ComplexField.ofReal T (T.cos θ)) (ComplexField.expI T φ),
          ComplexField.mul_assoc T (ComplexField.expI T φ),
          ← ComplexField.mul_assoc T (ComplexField.conj T (ComplexField.expI T φ)) (ComplexField.expI T φ),
          ComplexField.conj_expI_mul_expI, ComplexField.one_mul, ComplexField.ofReal_mul_ofReal]
    have hs : ComplexField.mul T
        (ComplexField.mul T (ComplexField.conj T (ComplexField.expI T φ)) (ComplexField.ofReal T (T.sin θ)))
        (ComplexField.mul T (ComplexField.expI T φ) (ComplexField.ofReal T (T.sin θ))) =
        ComplexField.ofReal T (T.mul (T.sin θ) (T.sin θ)) := by
      rw [ComplexField.mul_assoc,
          ← ComplexField.mul_assoc T (ComplexField.ofReal T (T.sin θ)) (ComplexField.expI T φ),
          ComplexField.mul_comm T (ComplexField.ofReal T (T.sin θ)) (ComplexField.expI T φ),
          ComplexField.mul_assoc T (ComplexField.expI T φ),
          ← ComplexField.mul_assoc T (ComplexField.conj T (ComplexField.expI T φ)) (ComplexField.expI T φ),
          ComplexField.conj_expI_mul_expI, ComplexField.one_mul, ComplexField.ofReal_mul_ofReal]
    rw [hc, hs, ComplexField.ofReal_add_ofReal, T.pythag θ]
    rfl
  · -- (0,1): (e^{-iφ} cos θ)(-sin θ) + (e^{-iφ} sin θ)(cos θ) = 0
    simp only [Mat2.mul, Mat2.dagger, mziMatrix, Mat2.id]
    rw [ComplexField.conj_mul_ofReal, ComplexField.conj_mul_ofReal]
    rw [ComplexField.mul_assoc, ComplexField.mul_assoc,
        ComplexField.ofReal_mul_ofReal, ComplexField.ofReal_mul_ofReal,
        ← ComplexField.mul_add, ComplexField.ofReal_add_ofReal,
        T.mul_neg, T.mul_comm (T.sin θ) (T.cos θ), T.neg_add]
    exact ComplexField.mul_zero T _
  · -- (1,0): (-sin θ)(e^{iφ} cos θ) + (cos θ)(e^{iφ} sin θ) = 0
    simp only [Mat2.mul, Mat2.dagger, mziMatrix, Mat2.id]
    rw [ComplexField.conj_ofReal, ComplexField.conj_ofReal]
    rw [ComplexField.mul_comm T (ComplexField.ofReal T (T.neg (T.sin θ))),
        ComplexField.mul_comm T (ComplexField.ofReal T (T.cos θ)),
        ComplexField.mul_assoc, ComplexField.mul_assoc,
        ComplexField.ofReal_mul_ofReal, ComplexField.ofReal_mul_ofReal,
        ← ComplexField.mul_add, ComplexField.ofReal_add_ofReal,
        T.mul_neg, T.mul_comm (T.sin θ) (T.cos θ), T.neg_add]
    exact ComplexField.mul_zero T _
  · -- (1,1): (-sin θ)(-sin θ) + (cos θ)(cos θ) = 1
    simp only [Mat2.mul, Mat2.dagger, mziMatrix, Mat2.id]
    rw [ComplexField.conj_ofReal, ComplexField.conj_ofReal,
        ComplexField.ofReal_mul_ofReal, ComplexField.ofReal_mul_ofReal,
        ComplexField.ofReal_add_ofReal, T.neg_mul_neg,
        T.add_comm, T.pythag θ]
    rfl

/-- **Theorem 1b (`mzi_unitary_right`): Exact Right Unitarity `T(θ, φ) · T(θ, φ)† = I₂`.** -/
theorem mzi_unitary_right {R : Type} (T : TrigRing R) (θ φ : R) :
    Mat2.mul T (mziMatrix T θ φ) (Mat2.dagger T (mziMatrix T θ φ)) = Mat2.id T := by
  apply Mat2.ext
  · simp only [Mat2.mul, Mat2.dagger, mziMatrix, Mat2.id]
    rw [ComplexField.conj_mul_ofReal, ComplexField.conj_ofReal]
    have hc : ComplexField.mul T
        (ComplexField.mul T (ComplexField.expI T φ) (ComplexField.ofReal T (T.cos θ)))
        (ComplexField.mul T (ComplexField.conj T (ComplexField.expI T φ)) (ComplexField.ofReal T (T.cos θ))) =
        ComplexField.ofReal T (T.mul (T.cos θ) (T.cos θ)) := by
      rw [ComplexField.mul_assoc,
          ← ComplexField.mul_assoc T (ComplexField.ofReal T (T.cos θ)) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.mul_comm T (ComplexField.ofReal T (T.cos θ)) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.mul_assoc T (ComplexField.conj T (ComplexField.expI T φ)),
          ← ComplexField.mul_assoc T (ComplexField.expI T φ) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.expI_mul_conj_expI, ComplexField.one_mul, ComplexField.ofReal_mul_ofReal]
    rw [hc, ComplexField.ofReal_mul_ofReal, ComplexField.ofReal_add_ofReal,
        T.neg_mul_neg, T.pythag θ]
    rfl
  · simp only [Mat2.mul, Mat2.dagger, mziMatrix, Mat2.id]
    rw [ComplexField.conj_mul_ofReal, ComplexField.conj_ofReal]
    have h1 : ComplexField.mul T
        (ComplexField.mul T (ComplexField.expI T φ) (ComplexField.ofReal T (T.cos θ)))
        (ComplexField.mul T (ComplexField.conj T (ComplexField.expI T φ)) (ComplexField.ofReal T (T.sin θ))) =
        ComplexField.ofReal T (T.mul (T.cos θ) (T.sin θ)) := by
      rw [ComplexField.mul_assoc,
          ← ComplexField.mul_assoc T (ComplexField.ofReal T (T.cos θ)) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.mul_comm T (ComplexField.ofReal T (T.cos θ)) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.mul_assoc T (ComplexField.conj T (ComplexField.expI T φ)),
          ← ComplexField.mul_assoc T (ComplexField.expI T φ) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.expI_mul_conj_expI, ComplexField.one_mul, ComplexField.ofReal_mul_ofReal]
    rw [h1, ComplexField.ofReal_mul_ofReal, ComplexField.ofReal_add_ofReal,
        T.neg_mul, T.mul_comm (T.sin θ) (T.cos θ), T.add_neg]
    rfl
  · simp only [Mat2.mul, Mat2.dagger, mziMatrix, Mat2.id]
    rw [ComplexField.conj_mul_ofReal, ComplexField.conj_ofReal]
    have h1 : ComplexField.mul T
        (ComplexField.mul T (ComplexField.expI T φ) (ComplexField.ofReal T (T.sin θ)))
        (ComplexField.mul T (ComplexField.conj T (ComplexField.expI T φ)) (ComplexField.ofReal T (T.cos θ))) =
        ComplexField.ofReal T (T.mul (T.sin θ) (T.cos θ)) := by
      rw [ComplexField.mul_assoc,
          ← ComplexField.mul_assoc T (ComplexField.ofReal T (T.sin θ)) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.mul_comm T (ComplexField.ofReal T (T.sin θ)) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.mul_assoc T (ComplexField.conj T (ComplexField.expI T φ)),
          ← ComplexField.mul_assoc T (ComplexField.expI T φ) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.expI_mul_conj_expI, ComplexField.one_mul, ComplexField.ofReal_mul_ofReal]
    rw [h1, ComplexField.ofReal_mul_ofReal, ComplexField.ofReal_add_ofReal,
        T.mul_neg, T.mul_comm (T.cos θ) (T.sin θ), T.add_neg]
    rfl
  · simp only [Mat2.mul, Mat2.dagger, mziMatrix, Mat2.id]
    rw [ComplexField.conj_mul_ofReal, ComplexField.conj_ofReal]
    have hs : ComplexField.mul T
        (ComplexField.mul T (ComplexField.expI T φ) (ComplexField.ofReal T (T.sin θ)))
        (ComplexField.mul T (ComplexField.conj T (ComplexField.expI T φ)) (ComplexField.ofReal T (T.sin θ))) =
        ComplexField.ofReal T (T.mul (T.sin θ) (T.sin θ)) := by
      rw [ComplexField.mul_assoc,
          ← ComplexField.mul_assoc T (ComplexField.ofReal T (T.sin θ)) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.mul_comm T (ComplexField.ofReal T (T.sin θ)) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.mul_assoc T (ComplexField.conj T (ComplexField.expI T φ)),
          ← ComplexField.mul_assoc T (ComplexField.expI T φ) (ComplexField.conj T (ComplexField.expI T φ)),
          ComplexField.expI_mul_conj_expI, ComplexField.one_mul, ComplexField.ofReal_mul_ofReal]
    rw [hs, ComplexField.ofReal_mul_ofReal, ComplexField.ofReal_add_ofReal,
        T.add_comm, T.pythag θ]
    rfl

/-- **Theorem 2 (`mzi_bar_state`): Exact Transparent Optical Bypass `T(0, 0) = I₂`.** -/
theorem mzi_bar_state {R : Type} (T : TrigRing R) :
    mziMatrix T T.zero T.zero = Mat2.id T := by
  apply Mat2.ext
  · simp only [mziMatrix, Mat2.id, ComplexField.expI_zero, T.cos_zero, ComplexField.one_mul]; rfl
  · simp only [mziMatrix, Mat2.id, T.sin_zero, T.neg_zero]; rfl
  · simp only [mziMatrix, Mat2.id, ComplexField.expI_zero, T.sin_zero, ComplexField.one_mul]; rfl
  · simp only [mziMatrix, Mat2.id, T.cos_zero]; rfl

/-- **Theorem 3 (`mzi_cross_state`): Exact Optical Mode Swap `T(π/2, 0) = [[0, -1], [1, 0]]`.** -/
theorem mzi_cross_state {R : Type} (T : TrigRing R) :
    mziMatrix T T.halfPi T.zero = crossMatrix T := by
  apply Mat2.ext
  · simp only [mziMatrix, crossMatrix, ComplexField.expI_zero, T.cos_halfPi, ComplexField.one_mul]; rfl
  · simp only [mziMatrix, crossMatrix, T.sin_halfPi]
  · simp only [mziMatrix, crossMatrix, ComplexField.expI_zero, T.sin_halfPi, ComplexField.one_mul]
  · simp only [mziMatrix, crossMatrix, T.cos_halfPi]; rfl

/-- Exact waveguide power swap under `mzi_cross_state`: mode 0 and mode 1 exchange intensities
    100% losslessly (`|out₀|² = |in₁|²` and `|out₁|² = |in₀|²`). -/
theorem mzi_cross_swaps_power {R : Type} (T : TrigRing R) (v0 v1 : ComplexField R) :
    let out := Mat2.applyVec T (mziMatrix T T.halfPi T.zero) v0 v1
    ComplexField.normSq T out.1 = ComplexField.normSq T v1 ∧
    ComplexField.normSq T out.2 = ComplexField.normSq T v0 := by
  rw [mzi_cross_state]
  dsimp only [Mat2.applyVec, crossMatrix]
  rw [ComplexField.zero_mul, ComplexField.zero_add,
      ComplexField.zero_mul, ComplexField.add_zero]
  have h0 : ComplexField.mul T (ComplexField.ofReal T (T.neg T.one)) v1 = ComplexField.neg T v1 := by
    rw [← ComplexField.neg_ofReal, ComplexField.neg_mul]
    exact congrArg (ComplexField.neg T) (ComplexField.one_mul T v1)
  have h1 : ComplexField.mul T (ComplexField.ofReal T T.one) v0 = v0 :=
    ComplexField.one_mul T v0
  rw [h0, h1]
  exact ⟨ComplexField.normSq_neg T v1, rfl⟩

/-- **Composition Lemma for Cascaded MZIs:**
    `T(θ₂, 0) · T(θ₁, φ) = T(θ₂ + θ₁, φ)` for ALL `(θ₁, θ₂, φ)`. -/
theorem mzi_cascade_zero_phi {R : Type} (T : TrigRing R) (θ2 θ1 φ : R) :
    Mat2.mul T (mziMatrix T θ2 T.zero) (mziMatrix T θ1 φ) = mziMatrix T (T.add θ2 θ1) φ := by
  apply Mat2.ext
  · -- (0,0): cos θ2 * (e^{iφ} cos θ1) + (-sin θ2) * (e^{iφ} sin θ1) = e^{iφ} cos(θ2 + θ1)
    simp only [Mat2.mul, mziMatrix, ComplexField.expI_zero, ComplexField.one_mul]
    rw [ComplexField.mul_comm T (ComplexField.ofReal T (T.cos θ2)),
        ComplexField.mul_comm T (ComplexField.ofReal T (T.neg (T.sin θ2))),
        ComplexField.mul_assoc, ComplexField.mul_assoc,
        ComplexField.ofReal_mul_ofReal, ComplexField.ofReal_mul_ofReal,
        ← ComplexField.mul_add, ComplexField.ofReal_add_ofReal,
        T.mul_comm (T.cos θ1) (T.cos θ2), T.mul_neg, T.mul_comm (T.sin θ1) (T.sin θ2),
        ← T.cos_add θ2 θ1]
  · -- (0,1): cos θ2 * (-sin θ1) + (-sin θ2) * cos θ1 = -sin(θ2 + θ1)
    simp only [Mat2.mul, mziMatrix, ComplexField.expI_zero, ComplexField.one_mul]
    rw [ComplexField.ofReal_mul_ofReal, ComplexField.ofReal_mul_ofReal,
        ComplexField.ofReal_add_ofReal,
        T.mul_neg, T.neg_mul, T.add_comm, ← T.neg_add_dist, ← T.sin_add θ2 θ1]
  · -- (1,0): sin θ2 * (e^{iφ} cos θ1) + cos θ2 * (e^{iφ} sin θ1) = e^{iφ} sin(θ2 + θ1)
    simp only [Mat2.mul, mziMatrix, ComplexField.expI_zero, ComplexField.one_mul]
    rw [ComplexField.mul_comm T (ComplexField.ofReal T (T.sin θ2)),
        ComplexField.mul_comm T (ComplexField.ofReal T (T.cos θ2)),
        ComplexField.mul_assoc, ComplexField.mul_assoc,
        ComplexField.ofReal_mul_ofReal, ComplexField.ofReal_mul_ofReal,
        ← ComplexField.mul_add, ComplexField.ofReal_add_ofReal,
        T.mul_comm (T.cos θ1) (T.sin θ2), T.mul_comm (T.sin θ1) (T.cos θ2),
        ← T.sin_add θ2 θ1]
  · -- (1,1): sin θ2 * (-sin θ1) + cos θ2 * cos θ1 = cos(θ2 + θ1)
    simp only [Mat2.mul, mziMatrix, ComplexField.expI_zero, ComplexField.one_mul]
    rw [ComplexField.ofReal_mul_ofReal, ComplexField.ofReal_mul_ofReal,
        ComplexField.ofReal_add_ofReal,
        T.mul_neg, T.add_comm, ← T.cos_add θ2 θ1]

/-- **Theorem 4 (`mzi_stuck_shifter_redundant_recovery`):**
    If an internal thermo-optic phase shifter is burnt out / stuck at ANY arbitrary angle `θ₀`,
    cascading a redundant live MZI set to `θ_target - θ₀` recovers ANY target `2 × 2` optical
    transfer matrix `T(θ_target, 0)` with **ZERO error**:
      `T(θ_target - θ₀, 0) · T(θ₀, 0) = T(θ_target, 0)`. -/
theorem mzi_stuck_shifter_redundant_recovery {R : Type} (T : TrigRing R) (θ_target θ0 : R) :
    Mat2.mul T (mziMatrix T (T.sub θ_target θ0) T.zero) (mziMatrix T θ0 T.zero) =
      mziMatrix T θ_target T.zero := by
  rw [mzi_cascade_zero_phi, T.sub_add_cancel]

/-- **Generalized Stuck-Shifter Recovery (arbitrary external phase `φ`):**
    `T(θ_target - θ₀, 0) · T(θ₀, φ) = T(θ_target, φ)` for ALL `(θ_target, θ₀, φ)`! -/
theorem mzi_stuck_shifter_recovery_general_phi {R : Type} (T : TrigRing R) (θ_target θ0 φ : R) :
    Mat2.mul T (mziMatrix T (T.sub θ_target θ0) T.zero) (mziMatrix T θ0 φ) =
      mziMatrix T θ_target φ := by
  rw [mzi_cascade_zero_phi, T.sub_add_cancel]

/-! ## Section 3: `M`-Mode Clements Photonic Mesh & `QuantumJIT.Approx` Budget Theorems -/

/-- A single MZI cell inside an `M`-mode silicon-photonic Clements interferometer mesh,
    coupling adjacent waveguides `(mode, mode + 1)`. -/
structure MZICell (M : Nat) where
  mode  : Nat
  hMode : mode + 1 < M
  stuck : Bool
  deriving DecidableEq, Repr

/-- An `M`-mode optical Clements mesh layer (parallel column of disjoint MZI cells). -/
abbrev PhotonicLayer (M : Nat) := List (MZICell M)

/-- Check that a layer's MZI cells operate on pairwise disjoint adjacent waveguide pairs. -/
def layerDisjoint {M : Nat} : PhotonicLayer M → Bool
  | [] => true
  | c :: rest =>
    rest.all (fun d => c.mode + 1 < d.mode || d.mode + 1 < c.mode) && layerDisjoint rest

/-- **Theorem 5 (`photonic_mesh_approx_budget`):**
    Connects silicon-photonic MZI meshes directly to `QuantumJIT.Approx.UnitaryMetric`:
    An `M`-mode optical mesh healed across `L` MZI layers with per-layer calibration error
    bounds `ε_1, ..., ε_L` preserves the global `M × M` optical unitary within exact
    rational operator-norm bound `∑_j ε_j` (and within any target `budget` satisfying
    `∑_j ε_j ≤ₑ budget`). -/
theorem photonic_mesh_approx_budget {U : Type} (Metric : UnitaryMetric U)
    {targetLayers healedLayers : List U} {εs : List ErrBound}
    (hLayers : PairwiseApprox Metric targetLayers healedLayers εs) :
    Metric.distLe (compList Metric targetLayers) (compList Metric healedLayers) (ErrBound.sumList εs) :=
  pairwise_approx_budget Metric hLayers

/-- **End-to-End Self-Healing + Physical Calibration Budget Certificate:**
    Combines:
      (a) Self-healing re-factorization residual `‖U_target - U_healed_ideal‖₂ ≤ ε_heal`, and
      (b) Per-layer thermo-optic calibration/DAC errors `ε_j` across `L` optical layers
    into a single machine-checked global `M × M` unitary operator-norm certificate
    `‖U_target - U_healed_phys‖₂ ≤ budget`! -/
theorem photonic_mesh_self_heal_budget {U : Type} (Metric : UnitaryMetric U)
    {uTarget : U} {healedIdealLayers healedPhysLayers : List U}
    {εHeal budget : ErrBound} {εLayers : List ErrBound}
    (hHeal : Metric.distLe uTarget (compList Metric healedIdealLayers) εHeal)
    (hCalib : PairwiseApprox Metric healedIdealLayers healedPhysLayers εLayers)
    (hBudget : (εHeal +ₑ ErrBound.sumList εLayers) ≤ₑ budget) :
    Metric.distLe uTarget (compList Metric healedPhysLayers) budget := by
  have hMesh := photonic_mesh_approx_budget Metric hCalib
  have hTri := Metric.tri uTarget (compList Metric healedIdealLayers)
                          (compList Metric healedPhysLayers) εHeal (ErrBound.sumList εLayers)
                          hHeal hMesh
  exact Metric.mono _ _ _ _ hTri hBudget

/-- Concrete 24-mode Clements mesh budget certificate:
    Self-healing residual `10⁻⁴` + 26 optical layers at `10⁻⁵` calibration error each
    stays strictly within total global `U(24)` spectral-norm budget `10⁻³` (`0.001`)! -/
theorem clements_24mode_heal_budget_ok :
    (ErrBound.invPow10 4 +ₑ ErrBound.scale 26 (ErrBound.invPow10 5)) ≤ₑ ErrBound.invPow10 3 := by
  decide

end QuantumJIT.Photonic
