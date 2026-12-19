import QuantumJIT.Circuit

/-!
  QuantumJIT.Pauli: n-Qubit Symplectic (Phase-Free) Pauli Algebra & Clifford Conjugation.

  Pure core Lean 4.20.0 (no Mathlib, no `sorry`, no floating point).
  Reuses the `Gate n` / `Circuit n` syntax of `QuantumJIT.Circuit`.

  SCOPE: a `Pauli n` is a pair of bit masks (x, z).  Signs and phases are NOT tracked, so
  every statement is modulo ±1, ±i.  Conjugation is the standard symplectic update table;
  it is not formally connected to the state-vector semantics of `QuantumJIT.Circuit`
  (no theorem relates `conjGate` to `evalGate`).  X, Z and T act as the identity on the
  masks, which is correct for X and Z up to sign and is NOT meaningful for T, so results
  should only be applied to Clifford schedules (`isCliffordCircuit`).

  Proved:
    * homomorphism (`conjGate_mul`, `conjCircuit_mul`),
    * symplectic inner product / commutation invariance (`conjGate_preserves_sympInner`,
      `conj_preserves_commutation`, `conjCircuit_preserves_commutation`),
    * locality (`conjCircuit_preserves_outside`), used to lift active-support checks to
      large registers,
    * `DecidableEq (Pauli n)`, so concrete instances reduce by kernel `decide`.
-/

namespace QuantumJIT

/-- Unsigned symplectic `n`-qubit Pauli operator (`xMask` and `zMask` over `Fin n`).
    At qubit `q`: `(false, false) = I`, `(true, false) = X`, `(false, true) = Z`, `(true, true) = Y`. -/
structure Pauli (n : Nat) where
  xMask : Fin n → Bool
  zMask : Fin n → Bool

namespace Pauli

@[ext]
theorem ext {n : Nat} {p q : Pauli n}
    (hx : ∀ i : Fin n, p.xMask i = q.xMask i)
    (hz : ∀ i : Fin n, p.zMask i = q.zMask i) : p = q := by
  cases p
  cases q
  congr
  · funext i; exact hx i
  · funext i; exact hz i

/-- Identity Pauli operator `I^{⊗ n}`. -/
def id (n : Nat) : Pauli n :=
  ⟨fun _ => false, fun _ => false⟩

/-- Single-qubit `X_q`. -/
def singleX {n : Nat} (q : Fin n) : Pauli n :=
  ⟨fun i => i == q, fun _ => false⟩

/-- Single-qubit `Z_q`. -/
def singleZ {n : Nat} (q : Fin n) : Pauli n :=
  ⟨fun _ => false, fun i => i == q⟩

/-- Single-qubit `Y_q` (symplectic representation: both `X` and `Z` set on `q`). -/
def singleY {n : Nat} (q : Fin n) : Pauli n :=
  ⟨fun i => i == q, fun i => i == q⟩

/-- Pure-`X` Pauli operator supported on a list of qubits `qs` (XOR-accumulated). -/
def ofXSupport {n : Nat} : List (Fin n) → Pauli n
  | [] => Pauli.id n
  | q :: qs =>
    let rest := ofXSupport qs
    ⟨fun i => xor (i == q) (rest.xMask i), rest.zMask⟩

/-- Pure-`Z` Pauli operator supported on a list of qubits `qs` (XOR-accumulated). -/
def ofZSupport {n : Nat} : List (Fin n) → Pauli n
  | [] => Pauli.id n
  | q :: qs =>
    let rest := ofZSupport qs
    ⟨rest.xMask, fun i => xor (i == q) (rest.zMask i)⟩

/-- Symplectic Pauli multiplication (bitwise XOR on `xMask` and `zMask`). -/
def mul {n : Nat} (p q : Pauli n) : Pauli n :=
  ⟨fun i => xor (p.xMask i) (q.xMask i), fun i => xor (p.zMask i) (q.zMask i)⟩

/-- Whether Pauli `p` acts non-trivially (`X`, `Y`, or `Z`) on qubit `q`. -/
def isNonTrivialAt {n : Nat} (p : Pauli n) (q : Fin n) : Bool :=
  p.xMask q || p.zMask q

/-- Clear qubit `q` from Pauli `p` (sets `q` to `I`, e.g. to extract data-qubit support). -/
def clearQubit {n : Nat} (p : Pauli n) (q : Fin n) : Pauli n :=
  ⟨fun i => if i = q then false else p.xMask i,
   fun i => if i = q then false else p.zMask i⟩

/-- Clear all qubits in `qs` from Pauli `p`. -/
def clearQubits {n : Nat} (p : Pauli n) : List (Fin n) → Pauli n
  | [] => p
  | q :: qs => clearQubits (p.clearQubit q) qs

/-- Boolean membership test on `List (Fin n)`. -/
def memFin {n : Nat} (x : Fin n) : List (Fin n) → Bool
  | [] => false
  | q :: qs => (x == q) || memFin x qs

/-- Restrict Pauli `p` to qubits in `qs` (all other qubits set to `I`). -/
def restrict {n : Nat} (qs : List (Fin n)) (p : Pauli n) : Pauli n :=
  ⟨fun i => if memFin i qs then p.xMask i else false,
   fun i => if memFin i qs then p.zMask i else false⟩

/-! ### Decidable Equality on `Pauli n` (Kernel-Computable) -/

def eqBoolAux {n : Nat} (p q : Pauli n) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk =>
    let i : Fin n := ⟨k, hk⟩
    (p.xMask i == q.xMask i) && (p.zMask i == q.zMask i) &&
      eqBoolAux p q k (Nat.le_of_lt hk)

def eqBool {n : Nat} (p q : Pauli n) : Bool :=
  eqBoolAux p q n (Nat.le_refl n)

private theorem eqBoolAux_true_iff {n : Nat} (p q : Pauli n) :
    ∀ (k : Nat) (hk : k ≤ n),
      eqBoolAux p q k hk = true ↔
        ∀ i : Fin n, i.val < k → p.xMask i = q.xMask i ∧ p.zMask i = q.zMask i
  | 0, _ => by
    constructor
    · intro _ i hi; exact False.elim (Nat.not_lt_zero i.val hi)
    · intro _; rfl
  | k + 1, hk => by
    simp only [eqBoolAux, Bool.and_eq_true, beq_iff_eq]
    rw [eqBoolAux_true_iff p q k (Nat.le_of_lt hk)]
    constructor
    · rintro ⟨⟨hxk, hzk⟩, hrest⟩ i hi
      by_cases hlt : i.val < k
      · exact hrest i hlt
      · have heq : i = ⟨k, hk⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hi) (Nat.le_of_not_lt hlt))
        subst heq
        exact ⟨hxk, hzk⟩
    · intro hall
      refine ⟨hall ⟨k, hk⟩ (Nat.lt_succ_self k), ?_⟩
      intro i hi
      exact hall i (Nat.lt_succ_of_lt hi)

theorem eqBool_eq_true_iff {n : Nat} (p q : Pauli n) :
    eqBool p q = true ↔ p = q := by
  unfold eqBool
  rw [eqBoolAux_true_iff]
  constructor
  · intro h
    apply Pauli.ext
    · intro i; exact (h i i.isLt).1
    · intro i; exact (h i i.isLt).2
  · intro h i _
    subst h
    exact ⟨rfl, rfl⟩

instance {n : Nat} : BEq (Pauli n) where
  beq := eqBool

instance {n : Nat} : DecidableEq (Pauli n) := fun p q =>
  if h : eqBool p q = true then
    isTrue ((eqBool_eq_true_iff p q).mp h)
  else
    isFalse (fun heq => h ((eqBool_eq_true_iff p q).mpr heq))

/-! ### Pauli Weight & Logical-Axis Projection Weight -/

/-- Structurally-recursive binary-splitting range fold over `[lo, lo + len)`.
    Used for `O(log n)` depth kernel evaluation. -/
def treeBit {α : Type} (zero : α) (combine : α → α → α) (f : Nat → α) (n : Nat) :
    Nat → Nat → α
  | 0, i => if Nat.blt i n then f i else zero
  | d + 1, i => combine (treeBit zero combine f n d (2 * i))
                        (treeBit zero combine f n d (2 * i + 1))

def weightAux {n : Nat} (p : Pauli n) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    let i : Fin n := ⟨k, hk⟩
    (if p.isNonTrivialAt i then 1 else 0) + weightAux p k (Nat.le_of_lt hk)

/-- Hamming weight (number of qubits where `p` acts as `X`, `Y`, or `Z`). -/
def weight {n : Nat} (p : Pauli n) : Nat :=
  weightAux p n (Nat.le_refl n)

def weightOnAux {n : Nat} (p : Pauli n) (seen : List (Fin n)) : List (Fin n) → Nat
  | [] => 0
  | q :: qs =>
    if memFin q seen then weightOnAux p seen qs
    else (if p.isNonTrivialAt q then 1 else 0) + weightOnAux p (q :: seen) qs

/-- Weight of `p` restricted to a given qubit axis `qs` (duplicates automatically ignored). -/
def weightOn {n : Nat} (qs : List (Fin n)) (p : Pauli n) : Nat :=
  weightOnAux p [] qs

/-! ### Symplectic Inner Product & Commutation -/

/-- Local symplectic pairing at qubit `i`: `true` iff `p_i` and `q_i` anticommute. -/
def sympBit {n : Nat} (p q : Pauli n) (i : Fin n) : Bool :=
  xor (p.xMask i && q.zMask i) (p.zMask i && q.xMask i)

def sympInnerAux {n : Nat} (p q : Pauli n) : (k : Nat) → k ≤ n → Bool
  | 0, _ => false
  | k + 1, hk =>
    xor (sympBit p q ⟨k, hk⟩) (sympInnerAux p q k (Nat.le_of_lt hk))

/-- Total symplectic inner product over GF(2): `true` iff `p` and `q` anticommute. -/
def sympInner {n : Nat} (p q : Pauli n) : Bool :=
  sympInnerAux p q n (Nat.le_refl n)

/-- `true` iff `n`-qubit Pauli operators `p` and `q` commute (`P Q = Q P`). -/
def commutes {n : Nat} (p q : Pauli n) : Bool :=
  !(sympInner p q)

/-! ### Basic Pauli Group Laws (Valid for Arbitrary `n : Nat`) -/

private theorem xor_comm' (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_self' (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem xor_false' (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem false_xor' (a : Bool) : xor false a = a := by
  cases a <;> rfl

theorem mul_comm {n : Nat} (p q : Pauli n) : mul p q = mul q p := by
  apply Pauli.ext <;> intro i <;> exact xor_comm' _ _

theorem mul_assoc {n : Nat} (p q r : Pauli n) : mul (mul p q) r = mul p (mul q r) := by
  apply Pauli.ext <;> intro i <;> exact xor_assoc' _ _ _

theorem mul_self {n : Nat} (p : Pauli n) : mul p p = Pauli.id n := by
  apply Pauli.ext <;> intro i <;> exact xor_self' _

theorem mul_id {n : Nat} (p : Pauli n) : mul p (Pauli.id n) = p := by
  apply Pauli.ext <;> intro i <;> exact xor_false' _

theorem id_mul {n : Nat} (p : Pauli n) : mul (Pauli.id n) p = p := by
  apply Pauli.ext <;> intro i <;> exact false_xor' _

private theorem sympBit_comm {n : Nat} (p q : Pauli n) (i : Fin n) :
    sympBit p q i = sympBit q p i := by
  unfold sympBit
  cases p.xMask i <;> cases p.zMask i <;> cases q.xMask i <;> cases q.zMask i <;> rfl

private theorem sympBit_self {n : Nat} (p : Pauli n) (i : Fin n) :
    sympBit p p i = false := by
  unfold sympBit
  cases p.xMask i <;> cases p.zMask i <;> rfl

private theorem sympInnerAux_comm {n : Nat} (p q : Pauli n) :
    ∀ (k : Nat) (hk : k ≤ n), sympInnerAux p q k hk = sympInnerAux q p k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sympInnerAux, sympBit_comm, sympInnerAux_comm p q k (Nat.le_of_lt hk)]

private theorem sympInnerAux_self {n : Nat} (p : Pauli n) :
    ∀ (k : Nat) (hk : k ≤ n), sympInnerAux p p k hk = false
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sympInnerAux, sympBit_self, sympInnerAux_self p k (Nat.le_of_lt hk)]; rfl

theorem commutes_symm {n : Nat} (p q : Pauli n) : commutes p q = commutes q p := by
  unfold commutes sympInner
  rw [sympInnerAux_comm]

theorem commutes_self {n : Nat} (p : Pauli n) : commutes p p = true := by
  unfold commutes sympInner
  rw [sympInnerAux_self]
  rfl

end Pauli

/-! ## Exact Clifford Gate Conjugation (`U P U†`) on `Gate n` and `Circuit n` -/

/-- Decidable check that a gate belongs to the Clifford group (`X, Z, S, H, CX, CZ, SWAP`). -/
def isCliffordGate {n : Nat} : Gate n → Bool
  | .T _ => false
  | _    => true

/-- Decidable check that every gate in a circuit is Clifford. -/
def isCliffordCircuit {n : Nat} (c : Circuit n) : Bool :=
  c.all isCliffordGate

/-- Exact symplectic Clifford conjugation `g · p · g†` for all Clifford gates in `Gate n`.
    (For non-Clifford `T`, leaves `p` unchanged; all soundness lemmas assume Clifford gates.) -/
def conjGate {n : Nat} (g : Gate n) (p : Pauli n) : Pauli n :=
  match g with
  | .X _ => p
  | .Z _ => p
  | .T _ => p
  | .H q =>
    ⟨fun i => if i = q then p.zMask q else p.xMask i,
     fun i => if i = q then p.xMask q else p.zMask i⟩
  | .S q =>
    ⟨p.xMask,
     fun i => if i = q then xor (p.zMask q) (p.xMask q) else p.zMask i⟩
  | .CX c t =>
    if c = t then p
    else
      ⟨fun i => if i = t then xor (p.xMask t) (p.xMask c) else p.xMask i,
       fun i => if i = c then xor (p.zMask c) (p.zMask t) else p.zMask i⟩
  | .CZ a b =>
    if a = b then p
    else
      ⟨p.xMask,
       fun i => if i = a then xor (p.zMask a) (p.xMask b)
                else if i = b then xor (p.zMask b) (p.xMask a)
                else p.zMask i⟩
  | .SWAP a b =>
    ⟨fun i => if i = a then p.xMask b else if i = b then p.xMask a else p.xMask i,
     fun i => if i = a then p.zMask b else if i = b then p.zMask a else p.zMask i⟩

/-- Forward Clifford conjugation of a Pauli operator through a circuit `c`: `U P U†`. -/
def conjCircuit {n : Nat} : Circuit n → Pauli n → Pauli n
  | [], p => p
  | g :: gs, p => conjCircuit gs (conjGate g p)

/-- Backward Heisenberg propagation through a circuit `c`: `U† P U`.
    Since every Clifford generator in `Gate n` acts as an involution on unsigned symplectic
    Pauli masks, `conjCircuitBack c p = conjCircuit c.reverse p`. -/
def conjCircuitBack {n : Nat} (c : Circuit n) (p : Pauli n) : Pauli n :=
  conjCircuit c.reverse p

theorem conjCircuit_append {n : Nat} (c1 c2 : Circuit n) (p : Pauli n) :
    conjCircuit (c1 ++ c2) p = conjCircuit c2 (conjCircuit c1 p) := by
  induction c1 generalizing p with
  | nil => rfl
  | cons g gs ih => exact ih (conjGate g p)

/-! ## Symbolic Clifford Algebra Theorems (Valid for Arbitrary `n : Nat`) -/

private theorem xor_swap_mid (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Every Clifford gate conjugation is a Pauli group homomorphism. -/
theorem conjGate_mul {n : Nat} (g : Gate n) (p q : Pauli n) :
    conjGate g (Pauli.mul p q) = Pauli.mul (conjGate g p) (conjGate g q) := by
  cases g with
  | X _ => rfl
  | Z _ => rfl
  | T _ => rfl
  | H u =>
    apply Pauli.ext <;> intro i <;> simp only [conjGate, Pauli.mul] <;>
      by_cases hi : i = u <;> simp [hi]
  | S u =>
    apply Pauli.ext
    · intro i; rfl
    · intro i; simp only [conjGate, Pauli.mul]
      by_cases hi : i = u
      · subst hi; simp only [ite_true]; exact xor_swap_mid _ _ _ _
      · simp [hi]
  | CX c t =>
    by_cases hct : c = t
    · simp [conjGate, hct]
    · apply Pauli.ext <;> intro i <;> simp only [conjGate, hct, ite_false, Pauli.mul]
      · by_cases hi : i = t
        · subst hi; simp only [ite_true]; exact xor_swap_mid _ _ _ _
        · simp [hi]
      · by_cases hi : i = c
        · subst hi; simp only [ite_true]; exact xor_swap_mid _ _ _ _
        · simp [hi]
  | CZ a b =>
    by_cases hab : a = b
    · simp [conjGate, hab]
    · apply Pauli.ext
      · intro i; simp [conjGate, hab, Pauli.mul]
      · intro i; simp only [conjGate, hab, ite_false, Pauli.mul]
        by_cases hia : i = a
        · subst hia; simp only [ite_true]; exact xor_swap_mid _ _ _ _
        · by_cases hib : i = b
          · subst hib; simp only [hia, ite_false, ite_true]; exact xor_swap_mid _ _ _ _
          · simp [hia, hib]
  | SWAP a b =>
    apply Pauli.ext <;> intro i <;> simp only [conjGate, Pauli.mul] <;>
      by_cases hia : i = a
    · simp [hia]
    · simp only [hia, ite_false]; by_cases hib : i = b <;> simp [hib]
    · simp [hia]
    · simp only [hia, ite_false]; by_cases hib : i = b <;> simp [hib]

theorem conjCircuit_mul {n : Nat} (c : Circuit n) (p q : Pauli n) :
    conjCircuit c (Pauli.mul p q) = Pauli.mul (conjCircuit c p) (conjCircuit c q) := by
  induction c generalizing p q with
  | nil => rfl
  | cons g gs ih =>
    simp only [conjCircuit, conjGate_mul]
    exact ih (conjGate g p) (conjGate g q)

/-- Every gate in `Gate n` acts as an involution on unsigned symplectic Pauli masks. -/
theorem conjGate_involutive {n : Nat} (g : Gate n) (p : Pauli n) :
    conjGate g (conjGate g p) = p := by
  cases g with
  | X _ => rfl
  | Z _ => rfl
  | T _ => rfl
  | H u =>
    apply Pauli.ext <;> intro i <;> simp only [conjGate] <;>
      by_cases hi : i = u <;> simp [hi]
  | S u =>
    apply Pauli.ext
    · intro i; rfl
    · intro i; simp only [conjGate]
      by_cases hi : i = u
      · subst hi; simp only [ite_true]
        cases p.zMask i <;> cases p.xMask i <;> rfl
      · simp [hi]
  | CX c t =>
    by_cases hct : c = t
    · simp [conjGate, hct]
    · have htc : t ≠ c := Ne.symm hct
      apply Pauli.ext <;> intro i <;> simp only [conjGate, hct, htc, ite_false, ite_true]
      · by_cases hi : i = t
        · subst hi; simp only [ite_true]
          cases p.xMask i <;> cases p.xMask c <;> rfl
        · simp [hi]
      · by_cases hi : i = c
        · subst hi; simp only [ite_true]
          cases p.zMask i <;> cases p.zMask t <;> rfl
        · simp [hi]
  | CZ a b =>
    by_cases hab : a = b
    · simp [conjGate, hab]
    · have hba : b ≠ a := Ne.symm hab
      apply Pauli.ext
      · intro i; simp [conjGate, hab]
      · intro i; simp only [conjGate, hab, hba, ite_false, ite_true]
        by_cases hia : i = a
        · subst hia; simp only [ite_true]
          cases p.zMask i <;> cases p.xMask b <;> rfl
        · by_cases hib : i = b
          · subst hib; simp only [hia, ite_false, ite_true]
            cases p.zMask i <;> cases p.xMask a <;> rfl
          · simp [hia, hib]
  | SWAP a b =>
    apply Pauli.ext <;> intro i <;> simp only [conjGate]
    · by_cases hia : i = a
      · subst hia
        by_cases hab : i = b
        · simp [hab]
        · simp [hab, Ne.symm hab]
      · by_cases hib : i = b
        · subst hib; simp [hia]
        · simp [hia, hib]
    · by_cases hia : i = a
      · subst hia
        by_cases hab : i = b
        · simp [hab]
        · simp [hab, Ne.symm hab]
      · by_cases hib : i = b
        · subst hib; simp [hia]
        · simp [hia, hib]

theorem conj_involutive_cx {n : Nat} (c t : Fin n) (p : Pauli n) :
    conjGate (.CX c t) (conjGate (.CX c t) p) = p :=
  conjGate_involutive (.CX c t) p

theorem conjCircuit_back_cancel {n : Nat} (c : Circuit n) (p : Pauli n) :
    conjCircuit c (conjCircuitBack c p) = p := by
  induction c generalizing p with
  | nil => rfl
  | cons g gs ih =>
    unfold conjCircuitBack at ih ⊢
    simp only [List.reverse_cons, conjCircuit_append, conjCircuit, conjGate_involutive]
    exact ih p

theorem conjCircuitBack_cancel {n : Nat} (c : Circuit n) (p : Pauli n) :
    conjCircuitBack c (conjCircuit c p) = p := by
  induction c generalizing p with
  | nil => rfl
  | cons g gs ih =>
    unfold conjCircuitBack at ih ⊢
    simp only [List.reverse_cons, conjCircuit_append, conjCircuit]
    rw [ih (conjGate g p), conjGate_involutive]

/-! ### Exact Symplectic Commutation Invariance for Arbitrary `n : Nat` -/

private theorem sympInnerAux_delta_invariant {n : Nat}
    (p q p' q' : Pauli n) (u v : Fin n) (huv : u ≠ v) (delta : Bool)
    (hu : Pauli.sympBit p' q' u = xor (Pauli.sympBit p q u) delta)
    (hv : Pauli.sympBit p' q' v = xor (Pauli.sympBit p q v) delta)
    (hother : ∀ i : Fin n, i ≠ u → i ≠ v → Pauli.sympBit p' q' i = Pauli.sympBit p q i) :
    ∀ (k : Nat) (hk : k ≤ n),
      Pauli.sympInnerAux p' q' k hk =
        xor (Pauli.sympInnerAux p q k hk)
          (xor (if u.val < k then delta else false) (if v.val < k then delta else false))
  | 0, _ => by simp [Pauli.sympInnerAux]
  | k + 1, hk => by
    have ih := sympInnerAux_delta_invariant p q p' q' u v huv delta hu hv hother k (Nat.le_of_lt hk)
    simp only [Pauli.sympInnerAux, ih]
    by_cases hiu : (⟨k, hk⟩ : Fin n) = u
    · have hku : u.val = k := by rw [← hiu]
      have hkv : v.val ≠ k := fun hvk => huv (Fin.ext (by omega))
      have hult1 : u.val < k + 1 := by omega
      have hult0 : ¬(u.val < k) := by omega
      have hv_iff : (v.val < k + 1) ↔ (v.val < k) := by omega
      have hbit : Pauli.sympBit p' q' ⟨k, hk⟩ = xor (Pauli.sympBit p q ⟨k, hk⟩) delta := by
        rw [hiu]; exact hu
      rw [hbit]
      simp only [hult1, hult0, hv_iff, ite_true, ite_false]
      by_cases hvlt : v.val < k <;> simp only [hvlt, ite_true, ite_false] <;>
        cases Pauli.sympBit p q ⟨k, hk⟩ <;> cases Pauli.sympInnerAux p q k (Nat.le_of_lt hk) <;>
        cases delta <;> rfl
    · by_cases hiv : (⟨k, hk⟩ : Fin n) = v
      · have hkv : v.val = k := by rw [← hiv]
        have hku : u.val ≠ k := fun huk => hiu (Fin.ext huk.symm)
        have hvlt1 : v.val < k + 1 := by omega
        have hvlt0 : ¬(v.val < k) := by omega
        have hu_iff : (u.val < k + 1) ↔ (u.val < k) := by omega
        have hbit : Pauli.sympBit p' q' ⟨k, hk⟩ = xor (Pauli.sympBit p q ⟨k, hk⟩) delta := by
          rw [hiv]; exact hv
        rw [hbit]
        simp only [hvlt1, hvlt0, hu_iff, ite_true, ite_false]
        by_cases hult : u.val < k <;> simp only [hult, ite_true, ite_false] <;>
          cases Pauli.sympBit p q ⟨k, hk⟩ <;> cases Pauli.sympInnerAux p q k (Nat.le_of_lt hk) <;>
          cases delta <;> rfl
      · have hku : u.val ≠ k := fun h => hiu (Fin.ext h.symm)
        have hkv : v.val ≠ k := fun h => hiv (Fin.ext h.symm)
        have hu_iff : (u.val < k + 1) ↔ (u.val < k) := by omega
        have hv_iff : (v.val < k + 1) ↔ (v.val < k) := by omega
        have hbit : Pauli.sympBit p' q' ⟨k, hk⟩ = Pauli.sympBit p q ⟨k, hk⟩ := hother ⟨k, hk⟩ hiu hiv
        rw [hbit]
        simp only [hu_iff, hv_iff]
        by_cases hult : u.val < k <;> by_cases hvlt : v.val < k <;>
          simp only [hult, hvlt, ite_true, ite_false] <;>
          cases Pauli.sympBit p q ⟨k, hk⟩ <;> cases Pauli.sympInnerAux p q k (Nat.le_of_lt hk) <;>
          cases delta <;> rfl

private theorem sympInner_of_two_site_delta {n : Nat}
    (p q p' q' : Pauli n) (u v : Fin n) (huv : u ≠ v) (delta : Bool)
    (hu : Pauli.sympBit p' q' u = xor (Pauli.sympBit p q u) delta)
    (hv : Pauli.sympBit p' q' v = xor (Pauli.sympBit p q v) delta)
    (hother : ∀ i : Fin n, i ≠ u → i ≠ v → Pauli.sympBit p' q' i = Pauli.sympBit p q i) :
    Pauli.sympInner p' q' = Pauli.sympInner p q := by
  unfold Pauli.sympInner
  rw [sympInnerAux_delta_invariant p q p' q' u v huv delta hu hv hother n (Nat.le_refl n)]
  simp only [u.isLt, v.isLt, ite_true]
  cases Pauli.sympInnerAux p q n (Nat.le_refl n) <;> cases delta <;> rfl

private theorem sympInnerAux_pointwise {n : Nat} (p q p' q' : Pauli n)
    (h : ∀ i : Fin n, Pauli.sympBit p' q' i = Pauli.sympBit p q i) :
    ∀ (k : Nat) (hk : k ≤ n), Pauli.sympInnerAux p' q' k hk = Pauli.sympInnerAux p q k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [Pauli.sympInnerAux, h ⟨k, hk⟩, sympInnerAux_pointwise p q p' q' h k (Nat.le_of_lt hk)]

/-- Every Clifford gate preserves the symplectic inner product of any two `n`-qubit Paulis. -/
theorem conjGate_preserves_sympInner {n : Nat} (g : Gate n) (p q : Pauli n) :
    Pauli.sympInner (conjGate g p) (conjGate g q) = Pauli.sympInner p q := by
  cases g with
  | X _ => rfl
  | Z _ => rfl
  | T _ => rfl
  | H u =>
    unfold Pauli.sympInner
    apply sympInnerAux_pointwise
    intro i
    by_cases hi : i = u
    · subst hi; simp only [Pauli.sympBit, conjGate, ite_true]
      cases p.xMask i <;> cases p.zMask i <;> cases q.xMask i <;> cases q.zMask i <;> rfl
    · simp only [Pauli.sympBit, conjGate, hi, ite_false]
  | S u =>
    unfold Pauli.sympInner
    apply sympInnerAux_pointwise
    intro i
    by_cases hi : i = u
    · subst hi; simp only [Pauli.sympBit, conjGate, ite_true]
      cases p.xMask i <;> cases p.zMask i <;> cases q.xMask i <;> cases q.zMask i <;> rfl
    · simp only [Pauli.sympBit, conjGate, hi, ite_false]
  | CX c t =>
    by_cases hct : c = t
    · simp [conjGate, hct]
    · have htc : t ≠ c := Ne.symm hct
      apply sympInner_of_two_site_delta p q (conjGate (.CX c t) p) (conjGate (.CX c t) q) c t hct
        (xor (p.xMask c && q.zMask t) (p.zMask t && q.xMask c))
      · simp only [Pauli.sympBit, conjGate, hct, htc, ite_false, ite_true]
        cases p.xMask c <;> cases p.zMask c <;> cases p.zMask t <;>
          cases q.xMask c <;> cases q.zMask c <;> cases q.zMask t <;> rfl
      · simp only [Pauli.sympBit, conjGate, hct, htc, ite_false, ite_true]
        cases p.xMask t <;> cases p.xMask c <;> cases p.zMask t <;>
          cases q.xMask t <;> cases q.xMask c <;> cases q.zMask t <;> rfl
      · intro i hic hit
        simp only [Pauli.sympBit, conjGate, hct, hic, hit, ite_false]
  | CZ a b =>
    by_cases hab : a = b
    · simp [conjGate, hab]
    · have hba : b ≠ a := Ne.symm hab
      apply sympInner_of_two_site_delta p q (conjGate (.CZ a b) p) (conjGate (.CZ a b) q) a b hab
        (xor (p.xMask a && q.xMask b) (p.xMask b && q.xMask a))
      · simp only [Pauli.sympBit, conjGate, hab, hba, ite_false, ite_true]
        cases p.xMask a <;> cases p.zMask a <;> cases p.xMask b <;>
          cases q.xMask a <;> cases q.zMask a <;> cases q.xMask b <;> rfl
      · simp only [Pauli.sympBit, conjGate, hab, hba, ite_false, ite_true]
        cases p.xMask b <;> cases p.zMask b <;> cases p.xMask a <;>
          cases q.xMask b <;> cases q.zMask b <;> cases q.xMask a <;> rfl
      · intro i hia hib
        simp only [Pauli.sympBit, conjGate, hab, hia, hib, ite_false]
  | SWAP a b =>
    by_cases hab : a = b
    · subst hab
      unfold Pauli.sympInner
      apply sympInnerAux_pointwise
      intro i
      by_cases hi : i = a <;> simp [Pauli.sympBit, conjGate, hi]
    · have hba : b ≠ a := Ne.symm hab
      apply sympInner_of_two_site_delta p q (conjGate (.SWAP a b) p) (conjGate (.SWAP a b) q) a b hab
        (xor (Pauli.sympBit p q a) (Pauli.sympBit p q b))
      · simp only [Pauli.sympBit, conjGate, hab, hba, ite_false, ite_true]
        cases (xor (p.xMask a && q.zMask a) (p.zMask a && q.xMask a)) <;>
          cases (xor (p.xMask b && q.zMask b) (p.zMask b && q.xMask b)) <;> rfl
      · simp only [Pauli.sympBit, conjGate, hab, hba, ite_false, ite_true]
        cases (xor (p.xMask a && q.zMask a) (p.zMask a && q.xMask a)) <;>
          cases (xor (p.xMask b && q.zMask b) (p.zMask b && q.xMask b)) <;> rfl
      · intro i hia hib
        simp only [Pauli.sympBit, conjGate, hia, hib, ite_false]

/-- Every Clifford gate preserves commutation between any two `n`-qubit Pauli operators. -/
theorem conj_preserves_commutation {n : Nat} (g : Gate n) (p q : Pauli n) :
    Pauli.commutes (conjGate g p) (conjGate g q) = Pauli.commutes p q := by
  unfold Pauli.commutes
  rw [conjGate_preserves_sympInner]

/-- Every Clifford circuit preserves commutation between any two `n`-qubit Pauli operators. -/
theorem conjCircuit_preserves_commutation {n : Nat} (c : Circuit n) (p q : Pauli n) :
    Pauli.commutes (conjCircuit c p) (conjCircuit c q) = Pauli.commutes p q := by
  induction c generalizing p q with
  | nil => rfl
  | cons g gs ih =>
    simp only [conjCircuit]
    rw [ih (conjGate g p) (conjGate g q), conj_preserves_commutation]

/-! ## Clifford Rewrite Soundness on Symplectic Pauli Frames -/

/-- The 4-CNOT dead-coupler bridge `[CX b c, CX a b, CX b c, CX a b]` conjugates
    EVERY `n`-qubit Pauli operator identically to direct `[CX a c]`! -/
theorem conj_cx_bridge_equiv {n : Nat} (a b c : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (p : Pauli n) :
    conjCircuit [Gate.CX b c, Gate.CX a b, Gate.CX b c, Gate.CX a b] p =
      conjCircuit [Gate.CX a c] p := by
  have hba : b ≠ a := Ne.symm hab
  have hcb : c ≠ b := Ne.symm hbc
  have hca : c ≠ a := Ne.symm hac
  apply Pauli.ext <;> intro i <;>
    simp only [conjCircuit, conjGate, hab, hbc, hac, hba, hcb, hca, ite_false, ite_true]
  · by_cases hi1 : i = b
    · subst hi1; simp only [hbc, ite_false, ite_true]
      cases p.xMask i <;> cases p.xMask a <;> rfl
    · by_cases hi2 : i = c
      · subst hi2; simp only [hi1, ite_false, ite_true]
        cases p.xMask i <;> cases p.xMask b <;> cases p.xMask a <;> rfl
      · simp [hi1, hi2]
  · by_cases hi1 : i = a
    · subst hi1; simp only [hab, hac, ite_false, ite_true]
      cases p.zMask i <;> cases p.zMask b <;> cases p.zMask c <;> rfl
    · by_cases hi2 : i = b
      · subst hi2; simp only [hi1, hbc, ite_false, ite_true]
        cases p.zMask i <;> cases p.zMask c <;> rfl
      · simp [hi1, hi2]

/-- 3-CNOT SWAP decomposition preserves Pauli conjugation for arbitrary `n`. -/
theorem conj_cx_swap_decomp {n : Nat} (a b : Fin n) (hab : a ≠ b) (p : Pauli n) :
    conjCircuit [Gate.CX a b, Gate.CX b a, Gate.CX a b] p =
      conjCircuit [Gate.SWAP a b] p := by
  have hba : b ≠ a := Ne.symm hab
  apply Pauli.ext <;> intro i <;>
    simp only [conjCircuit, conjGate, hab, hba, ite_false, ite_true]
  · by_cases hia : i = a
    · subst hia; simp only [hab, ite_false, ite_true]
      cases p.xMask i <;> cases p.xMask b <;> rfl
    · by_cases hib : i = b
      · subst hib; simp only [hia, ite_false, ite_true]
        cases p.xMask i <;> cases p.xMask a <;> rfl
      · simp [hia, hib]
  · by_cases hia : i = a
    · subst hia; simp only [hab, ite_false, ite_true]
      cases p.zMask i <;> cases p.zMask b <;> rfl
    · by_cases hib : i = b
      · subst hib; simp only [hia, ite_false, ite_true]
        cases p.zMask i <;> cases p.zMask a <;> rfl
      · simp [hia, hib]

/-- `[H t, CX c t, H t]` conjugates every Pauli identically to `[CZ c t]`. -/
theorem conj_cx_h_conjugate_cz {n : Nat} (c t : Fin n) (hct : c ≠ t) (p : Pauli n) :
    conjCircuit [Gate.H t, Gate.CX c t, Gate.H t] p =
      conjCircuit [Gate.CZ c t] p := by
  have htc : t ≠ c := Ne.symm hct
  apply Pauli.ext <;> intro i <;>
    simp only [conjCircuit, conjGate, hct, htc, ite_false, ite_true]
  · by_cases hit : i = t
    · subst hit; simp
    · simp [hit]
  · by_cases hic : i = c
    · subst hic; simp [hct]
    · by_cases hit : i = t
      · subst hit; simp [hic]
      · simp [hic, hit]

/-! ## Active-Support Lifting Theorems (O(|support|) Verification for Arbitrary `n : Nat`) -/

/-- Decidable check that `p` and `q` agree on every qubit in `supp`. -/
def Pauli.eqOn {n : Nat} (supp : List (Fin n)) (p q : Pauli n) : Bool :=
  supp.all fun i => (p.xMask i == q.xMask i) && (p.zMask i == q.zMask i)

/-- Symplectic inner product computed strictly over a duplicate-free active support `supp`. -/
def Pauli.sympInnerOn {n : Nat} (supp : List (Fin n)) (p q : Pauli n) : Bool :=
  supp.foldr (fun i acc => xor (Pauli.sympBit p q i) acc) false

/-- Decidable check that a gate touches only qubits inside `supp`. -/
def gateInSupport {n : Nat} (supp : List (Fin n)) : Gate n → Bool
  | .X q => Pauli.memFin q supp
  | .Z q => Pauli.memFin q supp
  | .S q => Pauli.memFin q supp
  | .T q => Pauli.memFin q supp
  | .H q => Pauli.memFin q supp
  | .CX c t => Pauli.memFin c supp && Pauli.memFin t supp
  | .CZ a b => Pauli.memFin a supp && Pauli.memFin b supp
  | .SWAP a b => Pauli.memFin a supp && Pauli.memFin b supp

/-- Decidable check that every gate in circuit `c` touches only qubits inside `supp`. -/
def circuitInSupport {n : Nat} (supp : List (Fin n)) (c : Circuit n) : Bool :=
  c.all (gateInSupport supp)

private theorem memFin_eq_true_iff_mem {n : Nat} (x : Fin n) (qs : List (Fin n)) :
    Pauli.memFin x qs = true ↔ x ∈ qs := by
  induction qs with
  | nil => simp [Pauli.memFin]
  | cons q qs ih =>
    simp only [Pauli.memFin, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

theorem Pauli.eqOn_sound {n : Nat} (supp : List (Fin n)) (p q : Pauli n)
    (heqOn : Pauli.eqOn supp p q = true)
    (hout : ∀ i : Fin n, Pauli.memFin i supp = false →
      p.xMask i = q.xMask i ∧ p.zMask i = q.zMask i) :
    p = q := by
  apply Pauli.ext
  · intro i
    cases hm : Pauli.memFin i supp
    · exact (hout i hm).1
    · have hmem : i ∈ supp := (memFin_eq_true_iff_mem i supp).mp hm
      unfold Pauli.eqOn at heqOn
      have h := List.all_eq_true.mp heqOn i hmem
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
  · intro i
    cases hm : Pauli.memFin i supp
    · exact (hout i hm).2
    · have hmem : i ∈ supp := (memFin_eq_true_iff_mem i supp).mp hm
      unfold Pauli.eqOn at heqOn
      have h := List.all_eq_true.mp heqOn i hmem
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.2

theorem Pauli.ofXSupport_outside {n : Nat} (qs : List (Fin n)) (i : Fin n)
    (h : Pauli.memFin i qs = false) :
    (Pauli.ofXSupport qs).xMask i = false ∧ (Pauli.ofXSupport qs).zMask i = false := by
  induction qs with
  | nil => exact ⟨rfl, rfl⟩
  | cons q qs ih =>
    simp only [Pauli.memFin, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rcases ih h.2 with ⟨hx, hz⟩
    simp [Pauli.ofXSupport, beq_false_of_ne h.1, hx, hz]

theorem Pauli.ofZSupport_outside {n : Nat} (qs : List (Fin n)) (i : Fin n)
    (h : Pauli.memFin i qs = false) :
    (Pauli.ofZSupport qs).xMask i = false ∧ (Pauli.ofZSupport qs).zMask i = false := by
  induction qs with
  | nil => exact ⟨rfl, rfl⟩
  | cons q qs ih =>
    simp only [Pauli.memFin, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rcases ih h.2 with ⟨hx, hz⟩
    simp [Pauli.ofZSupport, beq_false_of_ne h.1, hx, hz]

theorem conjGate_preserves_outside {n : Nat} (supp : List (Fin n)) (g : Gate n) (p : Pauli n)
    (hg : gateInSupport supp g = true) (i : Fin n) (hi : Pauli.memFin i supp = false) :
    (conjGate g p).xMask i = p.xMask i ∧ (conjGate g p).zMask i = p.zMask i := by
  have hne : ∀ q : Fin n, Pauli.memFin q supp = true → i ≠ q := by
    intro q hq heq; subst heq; rw [hi] at hq; cases hq
  cases g with
  | X _ => exact ⟨rfl, rfl⟩
  | Z _ => exact ⟨rfl, rfl⟩
  | T _ => exact ⟨rfl, rfl⟩
  | H q =>
    have hq := hne q hg
    simp [conjGate, hq]
  | S q =>
    have hq := hne q hg
    simp [conjGate, hq]
  | CX c t =>
    simp only [gateInSupport, Bool.and_eq_true] at hg
    have hc := hne c hg.1
    have ht := hne t hg.2
    by_cases hct : c = t <;> simp [conjGate, hct, hc, ht]
  | CZ a b =>
    simp only [gateInSupport, Bool.and_eq_true] at hg
    have ha := hne a hg.1
    have hb := hne b hg.2
    by_cases hab : a = b <;> simp [conjGate, hab, ha, hb]
  | SWAP a b =>
    simp only [gateInSupport, Bool.and_eq_true] at hg
    have ha := hne a hg.1
    have hb := hne b hg.2
    simp [conjGate, ha, hb]

theorem conjCircuit_preserves_outside {n : Nat} (supp : List (Fin n)) (c : Circuit n) (p : Pauli n)
    (hc : circuitInSupport supp c = true) (i : Fin n) (hi : Pauli.memFin i supp = false) :
    (conjCircuit c p).xMask i = p.xMask i ∧ (conjCircuit c p).zMask i = p.zMask i := by
  induction c generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    simp only [circuitInSupport, List.all_cons, Bool.and_eq_true] at hc
    have hrest := ih (conjGate g p) hc.2
    have hstep := conjGate_preserves_outside supp g p hc.1 i hi
    exact ⟨hrest.1.trans hstep.1, hrest.2.trans hstep.2⟩

theorem conjCircuitBack_preserves_outside {n : Nat} (supp : List (Fin n)) (c : Circuit n) (p : Pauli n)
    (hc : circuitInSupport supp c = true) (i : Fin n) (hi : Pauli.memFin i supp = false) :
    (conjCircuitBack c p).xMask i = p.xMask i ∧ (conjCircuitBack c p).zMask i = p.zMask i := by
  have hrev : circuitInSupport supp c.reverse = true := by
    unfold circuitInSupport at hc ⊢
    rw [List.all_eq_true] at hc ⊢
    intro g hg
    exact hc g (List.mem_reverse.mp hg)
  exact conjCircuit_preserves_outside supp c.reverse p hrev i hi

private def sympInnerOnLt {n : Nat} (p q : Pauli n) (k : Nat) : List (Fin n) → Bool
  | [] => false
  | u :: us => xor (if u.val < k then Pauli.sympBit p q u else false) (sympInnerOnLt p q k us)

private theorem sympInnerOnLt_notIn {n : Nat} (p q : Pauli n) (k : Nat) (hk : k < n) :
    ∀ (us : List (Fin n)), notIn ⟨k, hk⟩ us = true →
      sympInnerOnLt p q (k + 1) us = sympInnerOnLt p q k us
  | [], _ => rfl
  | u :: us, hni => by
    simp only [notIn, Bool.and_eq_true, bne_iff_ne] at hni
    have hne : u.val ≠ k := fun h => hni.1 (Fin.ext h.symm)
    have hiff : (u.val < k + 1) ↔ (u.val < k) := by omega
    simp only [sympInnerOnLt, hiff, sympInnerOnLt_notIn p q k hk us hni.2]

private theorem sympInnerOnLt_succ_mem {n : Nat} (p q : Pauli n) (k : Nat) (hk : k < n) :
    ∀ (us : List (Fin n)), allDistinct us = true → Pauli.memFin ⟨k, hk⟩ us = true →
      sympInnerOnLt p q (k + 1) us = xor (Pauli.sympBit p q ⟨k, hk⟩) (sympInnerOnLt p q k us)
  | [], _, hm => by simp [Pauli.memFin] at hm
  | u :: us, hnd, hm => by
    simp only [allDistinct, Bool.and_eq_true] at hnd
    simp only [Pauli.memFin, Bool.or_eq_true, beq_iff_eq] at hm
    by_cases heq : (⟨k, hk⟩ : Fin n) = u
    · subst heq
      have hlt1 : k < k + 1 := Nat.lt_succ_self k
      have hlt0 : ¬(k < k) := Nat.lt_irrefl k
      have hrest := sympInnerOnLt_notIn p q k hk us hnd.1
      simp only [sympInnerOnLt, hlt1, hlt0, ite_true, ite_false, hrest]
      cases Pauli.sympBit p q ⟨k, hk⟩ <;> cases sympInnerOnLt p q k us <;> rfl
    · have hmem : Pauli.memFin ⟨k, hk⟩ us = true := by
        cases hm with
        | inl h => exact absurd h heq
        | inr h => exact h
      have hne : u.val ≠ k := fun h => heq (Fin.ext h.symm)
      have hiff : (u.val < k + 1) ↔ (u.val < k) := by omega
      have ih := sympInnerOnLt_succ_mem p q k hk us hnd.2 hmem
      simp only [sympInnerOnLt, hiff, ih]
      cases (if u.val < k then Pauli.sympBit p q u else false) <;>
        cases Pauli.sympBit p q ⟨k, hk⟩ <;> cases sympInnerOnLt p q k us <;> rfl

private theorem memFin_false_of_notIn {n : Nat} (x : Fin n) :
    ∀ (us : List (Fin n)), Pauli.memFin x us = false → notIn x us = true
  | [], _ => rfl
  | u :: us, hm => by
    simp only [Pauli.memFin, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm
    simp only [notIn, Bool.and_eq_true, bne_iff_ne]
    exact ⟨hm.1, memFin_false_of_notIn x us hm.2⟩

private theorem sympInnerOnLt_full {n : Nat} (p q : Pauli n) :
    ∀ (us : List (Fin n)), sympInnerOnLt p q n us = Pauli.sympInnerOn us p q
  | [] => rfl
  | u :: us => by
    simp only [sympInnerOnLt, Pauli.sympInnerOn, List.foldr_cons, u.isLt, ite_true,
               sympInnerOnLt_full p q us]

/-- Exact active-support lifting theorem for commutation (arbitrary `n : Nat`):
    To decide `Pauli.commutes p q` on a 144-qubit (or 10,000-qubit) code, it suffices
    to evaluate `Pauli.sympInnerOn supp p q` strictly over the small duplicate-free
    support `supp` outside which `p` or `q` acts trivially! -/
theorem Pauli.commutes_eq_of_support {n : Nat} (supp : List (Fin n)) (p q : Pauli n)
    (hnd : allDistinct supp = true)
    (hout : ∀ i : Fin n, Pauli.memFin i supp = false → Pauli.sympBit p q i = false) :
    Pauli.commutes p q = !(Pauli.sympInnerOn supp p q) := by
  have haux : ∀ (k : Nat) (hk : k ≤ n), Pauli.sympInnerAux p q k hk = sympInnerOnLt p q k supp := by
    intro k hk
    induction k with
    | zero =>
      have h0 : ∀ us : List (Fin n), sympInnerOnLt p q 0 us = false := by
        intro us; induction us with
        | nil => rfl
        | cons u us ih => simp [sympInnerOnLt, ih]
      simp [Pauli.sympInnerAux, h0]
    | succ k ih =>
      simp only [Pauli.sympInnerAux, ih (Nat.le_of_lt hk)]
      cases hm : Pauli.memFin ⟨k, hk⟩ supp
      · have hzero := hout ⟨k, hk⟩ hm
        have hstay := sympInnerOnLt_notIn p q k hk supp (memFin_false_of_notIn ⟨k, hk⟩ supp hm)
        rw [hzero, hstay]
        cases sympInnerOnLt p q k supp <;> rfl
      · exact (sympInnerOnLt_succ_mem p q k hk supp hnd hm).symm
  unfold Pauli.commutes Pauli.sympInner
  rw [haux n (Nat.le_refl n), sympInnerOnLt_full]

end QuantumJIT
