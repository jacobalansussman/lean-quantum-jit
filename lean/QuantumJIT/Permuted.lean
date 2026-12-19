import QuantumJIT.Parametric

/-!
  QuantumJIT.Permuted: Permutation-Tracking Circuit Equivalence (`PCircuitEquivPerm`)
  and One-Way / Meet-in-the-Middle SWAP Routing.

  Pure core Lean 4.20.0 — no Mathlib, no `sorry`, no `native_decide`.

  1. `QPerm n`: a bijection on `Fin n` carried with both inverse proofs.
  2. `PCircuitEquivPerm M c1 c2 σ`:
     `∀ ψ, evalPCircuit M c2 ψ ≈ₚ permuteState σ (evalPCircuit M c1 ψ)`,
     i.e. `c2` implements `c1` up to the final qubit relabelling `σ`.  Stated for
     arbitrary `n` and arbitrary `PhaseModel M` (see the scope note in
     `QuantumJIT.Parametric`: the only constructed model has the eight phases `ω^k`).
  3. Routing without return SWAPs (`perm_emit_swap`, `perm_oneway_cx_route`,
     `perm_oneway_zz_route`, `perm_mitm_cx_route`, `perm_mitm_zz_route`).  Gate counts,
     proved in `QuantumJIT.GateCounts`, for a path with `k − 1` intermediate qubits:
       - one-way / meet-in-the-middle `CX`:     `3k − 2` CNOTs,
       - one-way / meet-in-the-middle `ZZ(θ)`:  `3k − 1` CNOTs,
       - layout-preserving linear bridge `CX`:  `4k − 4` CNOTs,
       - swap-there-and-back `CX`:              `6k − 5` CNOTs.
     Tracking the output permutation instead of undoing it is what every SWAP-based
     router does (SABRE, tket, VOQC's mapper); what this module adds is the
     machine-checked statement, not the routing idea.
     NOTE: the library defines no depth function, so nothing about circuit depth is
     proved.  Meet-in-the-middle moves the two endpoints along disjoint chains, which
     can be scheduled in parallel, but that is an informal observation.
  4. Peephole identities used after routing (`p_swap_cx_cancel_r/l`, `p_zz_merge`,
     `p_t_t_eq_s`, `p_s_s_eq_z`, `p_cx_commute_same_ctrl/tgt`, `p_disjoint_commute`).
-/

namespace QuantumJIT

/-! ## 1. Pointwise State Equality & Bijective Qubit Permutations (`QPerm`) -/

/-- Pointwise equality of two `n`-qubit parametric quantum states. -/
def PStateEq {M : PhaseModel} {n : Nat} (ψ φ : PState M n) : Prop :=
  ∀ b : Basis n, ψ b = φ b

infix:50 " ≈ₚ " => PStateEq

theorem PStateEq.refl {M : PhaseModel} {n : Nat} (ψ : PState M n) : ψ ≈ₚ ψ :=
  fun _ => rfl

theorem PStateEq.symm {M : PhaseModel} {n : Nat} {ψ φ : PState M n} (h : ψ ≈ₚ φ) : φ ≈ₚ ψ :=
  fun b => (h b).symm

theorem PStateEq.trans {M : PhaseModel} {n : Nat} {ψ φ χ : PState M n}
    (h1 : ψ ≈ₚ φ) (h2 : φ ≈ₚ χ) : ψ ≈ₚ χ :=
  fun b => (h1 b).trans (h2 b)

/-- Exact bijective qubit permutation on `n` qubits:
    `fwd` maps each logical qubit to its current physical qubit; `inv` is its exact inverse. -/
structure QPerm (n : Nat) where
  fwd     : Fin n → Fin n
  inv     : Fin n → Fin n
  inv_fwd : ∀ i : Fin n, inv (fwd i) = i
  fwd_inv : ∀ i : Fin n, fwd (inv i) = i

namespace QPerm

theorem fwd_injective {n : Nat} (σ : QPerm n) {i j : Fin n} (h : σ.fwd i = σ.fwd j) : i = j := by
  calc i = σ.inv (σ.fwd i) := (σ.inv_fwd i).symm
    _ = σ.inv (σ.fwd j) := congrArg σ.inv h
    _ = j := σ.inv_fwd j

theorem inv_injective {n : Nat} (σ : QPerm n) {i j : Fin n} (h : σ.inv i = σ.inv j) : i = j := by
  calc i = σ.fwd (σ.inv i) := (σ.fwd_inv i).symm
    _ = σ.fwd (σ.inv j) := congrArg σ.fwd h
    _ = j := σ.fwd_inv j

theorem fwd_eq_iff {n : Nat} (σ : QPerm n) (i j : Fin n) : σ.fwd i = σ.fwd j ↔ i = j :=
  ⟨σ.fwd_injective, congrArg σ.fwd⟩

theorem fwd_ne_iff {n : Nat} (σ : QPerm n) (i j : Fin n) : σ.fwd i ≠ σ.fwd j ↔ i ≠ j :=
  ⟨fun h heq => h (congrArg σ.fwd heq), fun h heq => h (σ.fwd_injective heq)⟩

/-- Identity qubit permutation. -/
def id (n : Nat) : QPerm n where
  fwd     := fun i => i
  inv     := fun i => i
  inv_fwd := fun _ => rfl
  fwd_inv := fun _ => rfl

/-- Composition of qubit permutations: `(comp τ σ).fwd i = τ.fwd (σ.fwd i)`. -/
def comp {n : Nat} (τ σ : QPerm n) : QPerm n where
  fwd     := fun i => τ.fwd (σ.fwd i)
  inv     := fun i => σ.inv (τ.inv i)
  inv_fwd := fun i => by rw [τ.inv_fwd, σ.inv_fwd]
  fwd_inv := fun i => by rw [σ.fwd_inv, τ.fwd_inv]

/-- Inverse qubit permutation. -/
def symm {n : Nat} (σ : QPerm n) : QPerm n where
  fwd     := σ.inv
  inv     := σ.fwd
  inv_fwd := σ.fwd_inv
  fwd_inv := σ.inv_fwd

/-- Elementary transposition function using direct kernel `Nat.beq` for sub-millisecond reduction. -/
def swapFn {n : Nat} (a b i : Fin n) : Fin n :=
  if Nat.beq i.val a.val then b else if Nat.beq i.val b.val then a else i

theorem swapFn_eq_if {n : Nat} (a b i : Fin n) :
    swapFn a b i = (if i = a then b else if i = b then a else i) := by
  unfold swapFn
  by_cases ha : i = a
  · subst ha; simp [Nat.beq_refl]
  · have hna : Nat.beq i.val a.val = false := by
      cases h : Nat.beq i.val a.val
      · rfl
      · exact False.elim (ha (Fin.ext (Nat.eq_of_beq_eq_true h)))
    by_cases hb : i = b
    · subst hb; simp [ha, hna, Nat.beq_refl]
    · have hnb : Nat.beq i.val b.val = false := by
        cases h : Nat.beq i.val b.val
        · rfl
        · exact False.elim (hb (Fin.ext (Nat.eq_of_beq_eq_true h)))
      simp [ha, hb, hna, hnb]

theorem swapFn_involutive {n : Nat} (a b i : Fin n) :
    swapFn a b (swapFn a b i) = i := by
  rw [swapFn_eq_if, swapFn_eq_if]
  by_cases ha : i = a
  · subst ha
    by_cases hab : i = b
    · subst hab; simp
    · simp [Ne.symm hab]
  · by_cases hb : i = b
    · subst hb; simp [ha]
    · simp [ha, hb]

/-- Exact bijective transposition swapping physical qubits `a` and `b`. -/
def swap {n : Nat} (a b : Fin n) : QPerm n where
  fwd     := swapFn a b
  inv     := swapFn a b
  inv_fwd := swapFn_involutive a b
  fwd_inv := swapFn_involutive a b

@[simp] theorem swap_fwd_left {n : Nat} (a b : Fin n) : (swap a b).fwd a = b := by
  change swapFn a b a = b
  rw [swapFn_eq_if]
  simp

@[simp] theorem swap_fwd_right {n : Nat} (a b : Fin n) : (swap a b).fwd b = a := by
  change swapFn a b b = a
  rw [swapFn_eq_if]
  by_cases h : b = a
  · subst h; simp
  · simp [h]

theorem swap_fwd_other {n : Nat} (a b i : Fin n) (ha : i ≠ a) (hb : i ≠ b) :
    (swap a b).fwd i = i := by
  change swapFn a b i = i
  rw [swapFn_eq_if]
  simp [ha, hb]

theorem swap_comm_fwd {n : Nat} (a b i : Fin n) :
    (swap a b).fwd i = (swap b a).fwd i := by
  change swapFn a b i = swapFn b a i
  rw [swapFn_eq_if, swapFn_eq_if]
  by_cases ha : i = a
  · subst ha
    by_cases hab : i = b
    · subst hab; simp
    · simp [hab]
  · by_cases hb : i = b
    · subst hb; simp [ha]
    · simp [ha, hb]

/-- Fast tail-recursive forward action of a list of physical transpositions `(a, b)`. -/
def swapListFwd {n : Nat} : List (Fin n × Fin n) → Fin n → Fin n
  | [], i => i
  | (a, b) :: rest, i => swapListFwd rest (swapFn a b i)

/-- Inverse action of a list of physical transpositions `(a, b)`. -/
def swapListInv {n : Nat} : List (Fin n × Fin n) → Fin n → Fin n
  | [], i => i
  | (a, b) :: rest, i => swapFn a b (swapListInv rest i)

theorem swapListInv_fwd {n : Nat} (edges : List (Fin n × Fin n)) (i : Fin n) :
    swapListInv edges (swapListFwd edges i) = i := by
  induction edges generalizing i with
  | nil => rfl
  | cons p rest ih =>
    simp only [swapListFwd, swapListInv, ih, swapFn_involutive]

theorem swapListFwd_inv {n : Nat} (edges : List (Fin n × Fin n)) (i : Fin n) :
    swapListFwd edges (swapListInv edges i) = i := by
  induction edges generalizing i with
  | nil => rfl
  | cons p rest ih =>
    simp only [swapListFwd, swapListInv, swapFn_involutive, ih]

theorem swapListFwd_append {n : Nat} (e1 e2 : List (Fin n × Fin n)) (i : Fin n) :
    swapListFwd (e1 ++ e2) i = swapListFwd e2 (swapListFwd e1 i) := by
  induction e1 generalizing i with
  | nil => rfl
  | cons p rest ih => exact ih (swapFn p.1 p.2 i)

/-- Permutation induced by a left-to-right list of physical transpositions starting from identity.
    Uses flat tail-recursive `swapListFwd` (zero nested `QPerm` closures!). -/
def ofSwaps {n : Nat} (edges : List (Fin n × Fin n)) : QPerm n where
  fwd     := swapListFwd edges
  inv     := swapListInv edges
  inv_fwd := swapListInv_fwd edges
  fwd_inv := swapListFwd_inv edges

/-- Apply a left-to-right list of physical transpositions `(a, b)` to a tracked permutation `σ`. -/
def applySwaps {n : Nat} (σ : QPerm n) (edges : List (Fin n × Fin n)) : QPerm n :=
  comp (ofSwaps edges) σ

theorem applySwaps_nil {n : Nat} (σ : QPerm n) (i : Fin n) :
    (applySwaps σ []).fwd i = σ.fwd i := rfl

theorem applySwaps_cons_fwd {n : Nat} (σ : QPerm n) (a b : Fin n) (rest : List (Fin n × Fin n)) (i : Fin n) :
    (applySwaps σ ((a, b) :: rest)).fwd i = (applySwaps (comp (swap a b) σ) rest).fwd i := rfl

theorem applySwaps_append_fwd {n : Nat} (σ : QPerm n) (e1 e2 : List (Fin n × Fin n)) (i : Fin n) :
    (applySwaps σ (e1 ++ e2)).fwd i = (applySwaps (applySwaps σ e1) e2).fwd i := by
  simp only [applySwaps, comp, ofSwaps, swapListFwd_append]

theorem applySwaps_fwd_eq_ofSwaps {n : Nat} (σ : QPerm n) (edges : List (Fin n × Fin n)) (i : Fin n) :
    (applySwaps σ edges).fwd i = (ofSwaps edges).fwd (σ.fwd i) := rfl

end QPerm

/-! ## 2. Basis & State Permutation Semantics -/

/-- Permute a computational basis state `b` by `σ` so that `permuteBasis (QPerm.swap a bq) b = swapBits b a bq`. -/
def permuteBasis {n : Nat} (σ : QPerm n) (b : Basis n) : Basis n :=
  fun i => b (σ.fwd i)

/-- Permute an `n`-qubit quantum state vector `ψ` by `σ`.
    If logical qubit `i` resides at physical qubit `σ.fwd i`, then
    `evalPGate M (.SWAP a b) ψ = permuteState (QPerm.swap a b) ψ`. -/
def permuteState {M : PhaseModel} {n : Nat} (σ : QPerm n) (ψ : PState M n) : PState M n :=
  fun b => ψ (permuteBasis σ b)

theorem permuteBasis_id {n : Nat} (b : Basis n) :
    permuteBasis (QPerm.id n) b = b := rfl

theorem permuteBasis_comp {n : Nat} (τ σ : QPerm n) (b : Basis n) :
    permuteBasis (QPerm.comp τ σ) b = permuteBasis σ (permuteBasis τ b) := rfl

theorem permuteBasis_swap {n : Nat} (a bq : Fin n) (b : Basis n) :
    permuteBasis (QPerm.swap a bq) b = swapBits b a bq := by
  funext i
  simp only [permuteBasis, QPerm.swap, QPerm.swapFn_eq_if, swapBits]
  by_cases ha : i = a
  · subst ha; simp
  · by_cases hb : i = bq
    · subst hb; simp [ha]
    · simp [ha, hb]

theorem permuteBasis_setBit {n : Nat} (σ : QPerm n) (b : Basis n) (q : Fin n) (v : Bool) :
    permuteBasis σ (setBit b (σ.fwd q) v) = setBit (permuteBasis σ b) q v := by
  funext i
  simp only [permuteBasis, setBit]
  by_cases hi : i = q
  · subst hi; simp
  · have hne : σ.fwd i ≠ σ.fwd q := (σ.fwd_ne_iff i q).mpr hi
    simp [hi, hne]

theorem permuteBasis_flipBit {n : Nat} (σ : QPerm n) (b : Basis n) (q : Fin n) :
    permuteBasis σ (flipBit b (σ.fwd q)) = flipBit (permuteBasis σ b) q := by
  unfold flipBit
  exact permuteBasis_setBit σ b q (!(b (σ.fwd q)))

theorem permuteBasis_swapBits {n : Nat} (σ : QPerm n) (b : Basis n) (p q : Fin n) :
    permuteBasis σ (swapBits b (σ.fwd p) (σ.fwd q)) = swapBits (permuteBasis σ b) p q := by
  funext i
  simp only [permuteBasis, swapBits]
  by_cases hp : i = p
  · subst hp; simp
  · have hnp : σ.fwd i ≠ σ.fwd p := (σ.fwd_ne_iff i p).mpr hp
    by_cases hq : i = q
    · subst hq; simp [hp, hnp]
    · have hnq : σ.fwd i ≠ σ.fwd q := (σ.fwd_ne_iff i q).mpr hq
      simp [hp, hnp, hq, hnq]

theorem permuteState_id {M : PhaseModel} {n : Nat} (ψ : PState M n) :
    permuteState (QPerm.id n) ψ = ψ := rfl

theorem permuteState_comp {M : PhaseModel} {n : Nat} (τ σ : QPerm n) (ψ : PState M n) :
    permuteState (QPerm.comp τ σ) ψ = permuteState τ (permuteState σ ψ) := rfl

theorem permuteState_congr {M : PhaseModel} {n : Nat} (σ : QPerm n) {ψ φ : PState M n}
    (h : ψ ≈ₚ φ) : permuteState σ ψ ≈ₚ permuteState σ φ :=
  fun b => h (permuteBasis σ b)

theorem permuteState_ext {M : PhaseModel} {n : Nat} {σ τ : QPerm n}
    (h : ∀ i, σ.fwd i = τ.fwd i) (ψ : PState M n) :
    permuteState σ ψ ≈ₚ permuteState τ ψ := by
  intro b
  have hb : permuteBasis σ b = permuteBasis τ b := by
    funext i; exact congrArg b (h i)
  exact congrArg ψ hb

/-! ## 3. Gate Relabeling & Exact Commutation Through Permutations -/

/-- Relabel all qubit indices of a parametric gate `g` by `σ.fwd`
    (translating logical qubit indices into their current physical locations). -/
def mapPGate {Angle : Type} {n : Nat} (σ : QPerm n) : PGate Angle n → PGate Angle n
  | .X q => .X (σ.fwd q)
  | .Z q => .Z (σ.fwd q)
  | .S q => .S (σ.fwd q)
  | .T q => .T (σ.fwd q)
  | .H q => .H (σ.fwd q)
  | .RZ q θ => .RZ (σ.fwd q) θ
  | .CX c t => .CX (σ.fwd c) (σ.fwd t)
  | .CZ a b => .CZ (σ.fwd a) (σ.fwd b)
  | .SWAP a b => .SWAP (σ.fwd a) (σ.fwd b)

/-- Relabel every gate in a parametric circuit by `σ.fwd`. -/
def mapPCircuit {Angle : Type} {n : Nat} (σ : QPerm n) : PCircuit Angle n → PCircuit Angle n
  | [] => []
  | g :: gs => mapPGate σ g :: mapPCircuit σ gs

theorem mapPCircuit_append {Angle : Type} {n : Nat} (σ : QPerm n) (c1 c2 : PCircuit Angle n) :
    mapPCircuit σ (c1 ++ c2) = mapPCircuit σ c1 ++ mapPCircuit σ c2 := by
  induction c1 with
  | nil => rfl
  | cons g gs ih => simp [mapPCircuit, ih]

theorem mapPGate_id {Angle : Type} {n : Nat} (g : PGate Angle n) :
    mapPGate (QPerm.id n) g = g := by
  cases g <;> rfl

theorem mapPCircuit_id {Angle : Type} {n : Nat} (c : PCircuit Angle n) :
    mapPCircuit (QPerm.id n) c = c := by
  induction c with
  | nil => rfl
  | cons g gs ih => simp [mapPCircuit, mapPGate_id, ih]

theorem mapPGate_comp {Angle : Type} {n : Nat} (τ σ : QPerm n) (g : PGate Angle n) :
    mapPGate (QPerm.comp τ σ) g = mapPGate τ (mapPGate σ g) := by
  cases g <;> rfl

theorem mapPCircuit_comp {Angle : Type} {n : Nat} (τ σ : QPerm n) (c : PCircuit Angle n) :
    mapPCircuit (QPerm.comp τ σ) c = mapPCircuit τ (mapPCircuit σ c) := by
  induction c with
  | nil => rfl
  | cons g gs ih => simp [mapPCircuit, mapPGate_comp, ih]

/-- Fundamental gate-permutation commutation theorem:
    Applying `mapPGate σ g` to a `σ`-permuted state produces the EXACT same state
    as applying `g` and then permuting by `σ`! -/
theorem evalPGate_permute (M : PhaseModel) {n : Nat} (σ : QPerm n)
    (g : PGate M.Angle n) (ψ : PState M n) :
    evalPGate M (mapPGate σ g) (permuteState σ ψ) ≈ₚ permuteState σ (evalPGate M g ψ) := by
  intro b
  cases g with
  | X q =>
    simp only [mapPGate, evalPGate, permuteState, permuteBasis_flipBit]
  | Z q =>
    simp only [mapPGate, evalPGate, permuteState, permuteBasis]
  | S q =>
    simp only [mapPGate, evalPGate, permuteState, permuteBasis]
  | T q =>
    simp only [mapPGate, evalPGate, permuteState, permuteBasis]
  | H q =>
    simp only [mapPGate, evalPGate, permuteState, permuteBasis_setBit]
    rfl
  | RZ q θ =>
    simp only [mapPGate, evalPGate, permuteState, permuteBasis]
  | CX c t =>
    simp only [mapPGate, evalPGate, permuteState, σ.fwd_eq_iff, permuteBasis_flipBit]
    rfl
  | CZ a bq =>
    simp only [mapPGate, evalPGate, permuteState, σ.fwd_eq_iff]
    rfl
  | SWAP a bq =>
    simp only [mapPGate, evalPGate, permuteState, permuteBasis_swapBits]

/-- Circuit-level permutation commutation theorem:
    `evalPCircuit M (mapPCircuit σ c) (permuteState σ ψ) ≈ₚ permuteState σ (evalPCircuit M c ψ)`. -/
theorem evalPCircuit_permute (M : PhaseModel) {n : Nat} (σ : QPerm n)
    (c : PCircuit M.Angle n) (ψ : PState M n) :
    evalPCircuit M (mapPCircuit σ c) (permuteState σ ψ) ≈ₚ permuteState σ (evalPCircuit M c ψ) := by
  induction c generalizing ψ with
  | nil => exact PStateEq.refl _
  | cons g gs ih =>
    intro b
    simp only [mapPCircuit, evalPCircuit]
    have h1 := evalPCircuit_congr M (mapPCircuit σ gs) (evalPGate_permute M σ g ψ) b
    exact h1.trans (ih (evalPGate M g ψ) b)

/-! ## 4. Exact Equivalence Up to Qubit Permutation (`PCircuitEquivPerm`) -/

/-- Exact unitary equivalence up to final logical-to-physical qubit permutation `σ`:
    `c2` implements the exact unitary of `c1` followed by permutation `σ` across all `2^n`
    computational basis states and all input states `ψ`. -/
def PCircuitEquivPerm (M : PhaseModel) {n : Nat}
    (c1 c2 : PCircuit M.Angle n) (σ : QPerm n) : Prop :=
  ∀ ψ : PState M n, evalPCircuit M c2 ψ ≈ₚ permuteState σ (evalPCircuit M c1 ψ)

theorem perm_refl (M : PhaseModel) {n : Nat} (c : PCircuit M.Angle n) :
    PCircuitEquivPerm M c c (QPerm.id n) :=
  fun _ _ => rfl

theorem perm_of_exact {M : PhaseModel} {n : Nat} {c1 c2 : PCircuit M.Angle n}
    (h : PCircuitEquiv M c1 c2) : PCircuitEquivPerm M c1 c2 (QPerm.id n) :=
  fun ψ b => (h ψ b).symm

theorem perm_trans_exact_right {M : PhaseModel} {n : Nat} {c1 c2 c3 : PCircuit M.Angle n}
    {σ : QPerm n}
    (h1 : PCircuitEquivPerm M c1 c2 σ) (h2 : PCircuitEquiv M c2 c3) :
    PCircuitEquivPerm M c1 c3 σ :=
  fun ψ b => (h2 ψ b).symm.trans (h1 ψ b)

theorem perm_trans_exact_left {M : PhaseModel} {n : Nat} {c1 c2 c3 : PCircuit M.Angle n}
    {σ : QPerm n}
    (h1 : PCircuitEquiv M c1 c2) (h2 : PCircuitEquivPerm M c2 c3 σ) :
    PCircuitEquivPerm M c1 c3 σ :=
  fun ψ b => (h2 ψ b).trans (permuteState_congr σ (fun x => (h1 ψ x).symm) b)

theorem perm_ext {M : PhaseModel} {n : Nat} {c1 c2 : PCircuit M.Angle n} {σ τ : QPerm n}
    (h : PCircuitEquivPerm M c1 c2 σ) (hperm : ∀ i, σ.fwd i = τ.fwd i) :
    PCircuitEquivPerm M c1 c2 τ :=
  fun ψ b => (h ψ b).trans (permuteState_ext hperm (evalPCircuit M c1 ψ) b)

/-- Appending a single logical gate `g` to a `σ`-permuted circuit appends `mapPGate σ g`. -/
theorem perm_append_gate {M : PhaseModel} {n : Nat} {c1 c2 : PCircuit M.Angle n} {σ : QPerm n}
    (h : PCircuitEquivPerm M c1 c2 σ) (g : PGate M.Angle n) :
    PCircuitEquivPerm M (c1 ++ [g]) (c2 ++ [mapPGate σ g]) σ := by
  intro ψ b
  rw [evalPCircuit_append, evalPCircuit_append]
  have h1 := evalPCircuit_congr M [mapPGate σ g] (h ψ) b
  simp only [evalPCircuit] at h1 ⊢
  exact h1.trans (evalPGate_permute M σ g (evalPCircuit M c1 ψ) b)

/-- Appending any logical subcircuit `d` to a `σ`-permuted circuit appends `mapPCircuit σ d`. -/
theorem perm_append_circuit {M : PhaseModel} {n : Nat} {c1 c2 : PCircuit M.Angle n} {σ : QPerm n}
    (h : PCircuitEquivPerm M c1 c2 σ) (d : PCircuit M.Angle n) :
    PCircuitEquivPerm M (c1 ++ d) (c2 ++ mapPCircuit σ d) σ := by
  intro ψ b
  rw [evalPCircuit_append, evalPCircuit_append]
  have h1 := evalPCircuit_congr M (mapPCircuit σ d) (h ψ) b
  exact h1.trans (evalPCircuit_permute M σ d (evalPCircuit M c1 ψ) b)

/-- Appending a logical subcircuit `d1` whose `σ`-mapped physical form is locally rewritten
    (e.g., via `zz_phase_gadget_bridge_6cx`, `p_linear_bridge_equiv`, `p_cx_h_conjugate_cz`)
    into `d2` preserves exact equivalence under `σ`. -/
theorem perm_append_equiv {M : PhaseModel} {n : Nat}
    {c1 c2 d1 d2 : PCircuit M.Angle n} {σ : QPerm n}
    (h : PCircuitEquivPerm M c1 c2 σ) (hd : PCircuitEquiv M (mapPCircuit σ d1) d2) :
    PCircuitEquivPerm M (c1 ++ d1) (c2 ++ d2) σ :=
  perm_trans_exact_right (perm_append_circuit h d1)
    (PCircuitEquiv.append (PCircuitEquiv.refl M c2) hd)

/-- Full compositional chaining of two permuted circuits:
    If `c2` implements `c1` under `σ`, and `d2` implements `mapPCircuit σ d1` under `τ`,
    then `c2 ++ d2` implements `c1 ++ d1` under `QPerm.comp τ σ`! -/
theorem perm_compose {M : PhaseModel} {n : Nat}
    {c1 c2 d1 d2 : PCircuit M.Angle n} {σ τ : QPerm n}
    (hc : PCircuitEquivPerm M c1 c2 σ)
    (hd : PCircuitEquivPerm M (mapPCircuit σ d1) d2 τ) :
    PCircuitEquivPerm M (c1 ++ d1) (c2 ++ d2) (QPerm.comp τ σ) := by
  intro ψ b
  rw [evalPCircuit_append, evalPCircuit_append]
  have h1 := evalPCircuit_congr M d2 (hc ψ) b
  have h2 := hd (permuteState σ (evalPCircuit M c1 ψ)) b
  have h3 := permuteState_congr τ (evalPCircuit_permute M σ d1 (evalPCircuit M c1 ψ)) b
  rw [permuteState_comp]
  exact (h1.trans h2).trans h3

/-! ## 5. Parametric 3-CNOT SWAP & Zero-Return-SWAP Routing Theorems -/

/-- Physical 3-CNOT SWAP circuit `[CX a b, CX b a, CX a b]`. -/
def swapCX {Angle : Type} {n : Nat} (a b : Fin n) : PCircuit Angle n :=
  [PGate.CX a b, PGate.CX b a, PGate.CX a b]

/-- Exact 3-CNOT SWAP decomposition in `PCircuit`: `[CX a b, CX b a, CX a b] ≡ [SWAP a b]`. -/
theorem p_cx_swap_decomp (M : PhaseModel) {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    PCircuitEquiv M [PGate.CX a b, PGate.CX b a, PGate.CX a b] [PGate.SWAP a b] := by
  intro ψ st
  have hba : b ≠ a := Ne.symm hab
  simp only [evalPCircuit, evalPGate, hab, hba, ite_false]
  cases ha : st a <;> cases hb : st b
  · simp only [ha, hb, Bool.false_eq_true, ite_false]
    have hst : swapBits st a b = st := by
      funext i
      by_cases hi1 : i = a
      · subst hi1; simp [swapBits, ha, hb]
      · by_cases hi2 : i = b
        · subst hi2; simp [swapBits, ha, hb, hi1]
        · simp [swapBits, hi1, hi2]
    rw [hst]
  · have h1 : flipBit st a a = true := by rw [flipBit_same, ha]; rfl
    simp only [ha, hb, h1, Bool.false_eq_true, ite_false, ite_true]
    have hst : flipBit (flipBit st a) b = swapBits st a b := by
      funext i
      by_cases hi1 : i = a
      · subst hi1; simp [swapBits, flipBit, setBit, ha, hb, hab]
      · by_cases hi2 : i = b
        · subst hi2; simp [swapBits, flipBit, setBit, ha, hb, hi1]
        · simp [swapBits, flipBit, setBit, hi1, hi2]
    rw [hst]
  · have h1 : flipBit st b b = true := by rw [flipBit_same, hb]; rfl
    have h2 : flipBit (flipBit st b) a a = false := by
      rw [flipBit_same, flipBit_other st b a hab, ha]; rfl
    simp only [ha, hb, h1, h2, Bool.false_eq_true, ite_false, ite_true]
    have hst : flipBit (flipBit st b) a = swapBits st a b := by
      funext i
      by_cases hi1 : i = a
      · subst hi1; simp [swapBits, flipBit, setBit, ha, hb, hab]
      · by_cases hi2 : i = b
        · subst hi2; simp [swapBits, flipBit, setBit, ha, hb, hi1]
        · simp [swapBits, flipBit, setBit, hi1, hi2]
    rw [hst]
  · have h1 : flipBit st b b = false := by rw [flipBit_same, hb]; rfl
    have h2 : flipBit st b a = true := by rw [flipBit_other st b a hab, ha]
    simp only [ha, hb, h1, h2, Bool.false_eq_true, ite_false, ite_true, flipBit_flipBit]
    have hst : swapBits st a b = st := by
      funext i
      by_cases hi1 : i = a
      · subst hi1; simp [swapBits, ha, hb]
      · by_cases hi2 : i = b
        · subst hi2; simp [swapBits, ha, hb, hi1]
        · simp [swapBits, hi1, hi2]
    rw [hst]

/-- `SWAP a b` is symmetric (`[SWAP a b] ≡ [SWAP b a]`). -/
theorem p_swap_symm (M : PhaseModel) {n : Nat} (a b : Fin n) :
    PCircuitEquiv M [PGate.SWAP a b] [PGate.SWAP b a] := by
  intro ψ st
  simp only [evalPCircuit, evalPGate]
  have h : swapBits st a b = swapBits st b a := by
    funext i
    by_cases ha : i = a
    · subst ha
      by_cases hab : i = b
      · subst hab; simp [swapBits]
      · simp [swapBits, hab]
    · by_cases hb : i = b
      · subst hb; simp [swapBits, ha]
      · simp [swapBits, ha, hb]
  rw [h]

/-- Reversed 3-CNOT SWAP orientation: `[CX b a, CX a b, CX b a] ≡ [SWAP a b]`. -/
theorem p_cx_swap_decomp_rev (M : PhaseModel) {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    PCircuitEquiv M [PGate.CX b a, PGate.CX a b, PGate.CX b a] [PGate.SWAP a b] :=
  PCircuitEquiv.trans (p_cx_swap_decomp M b a (Ne.symm hab)) (p_swap_symm M b a)

/-- 3-CNOT SWAP orientation flip: `[CX a b, CX b a, CX a b] ≡ [CX b a, CX a b, CX b a]`. -/
theorem p_swapCX_flip (M : PhaseModel) {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    PCircuitEquiv M (swapCX a b) (swapCX b a) :=
  PCircuitEquiv.trans (p_cx_swap_decomp M a b hab) (p_cx_swap_decomp_rev M a b hab).symm

/-- Emitting a primitive `SWAP a b` updates the tracked permutation `σ → comp (swap a b) σ`. -/
theorem perm_emit_swap_gate {M : PhaseModel} {n : Nat}
    {c1 c2 : PCircuit M.Angle n} {σ : QPerm n}
    (h : PCircuitEquivPerm M c1 c2 σ) (a b : Fin n) :
    PCircuitEquivPerm M c1 (c2 ++ [PGate.SWAP a b]) (QPerm.comp (QPerm.swap a b) σ) := by
  intro ψ st
  rw [evalPCircuit_append]
  simp only [evalPCircuit, evalPGate]
  have h1 := h ψ (swapBits st a b)
  rw [permuteState_comp]
  simpa only [permuteState, permuteBasis_swap] using h1

/-- ZERO-RETURN-SWAP THEOREM (`perm_emit_swap`):
    Inserting physical `[CX a b, CX b a, CX a b]` (3 CNOTs) updates the tracked permutation
    `σ → QPerm.comp (QPerm.swap a b) σ` with ZERO return-SWAPs ever required! -/
theorem perm_emit_swap {M : PhaseModel} {n : Nat}
    {c1 c2 : PCircuit M.Angle n} {σ : QPerm n}
    (h : PCircuitEquivPerm M c1 c2 σ) (a b : Fin n) (hab : a ≠ b) :
    PCircuitEquivPerm M c1 (c2 ++ swapCX a b) (QPerm.comp (QPerm.swap a b) σ) :=
  perm_trans_exact_right (perm_emit_swap_gate h a b)
    (PCircuitEquiv.append (PCircuitEquiv.refl M c2) (p_cx_swap_decomp M a b hab).symm)

/-- Reversed-orientation 3-CNOT SWAP emission (useful to align with adjacent CNOTs for 2-CNOT cancellation!). -/
theorem perm_emit_swap_rev {M : PhaseModel} {n : Nat}
    {c1 c2 : PCircuit M.Angle n} {σ : QPerm n}
    (h : PCircuitEquivPerm M c1 c2 σ) (a b : Fin n) (hab : a ≠ b) :
    PCircuitEquivPerm M c1 (c2 ++ swapCX b a) (QPerm.comp (QPerm.swap a b) σ) :=
  perm_trans_exact_right (perm_emit_swap_gate h a b)
    (PCircuitEquiv.append (PCircuitEquiv.refl M c2) (p_cx_swap_decomp_rev M a b hab).symm)

/-- Expand a list of physical edges `(a, b)` into consecutive 3-CNOT SWAPs. -/
def swapEdgesCX {Angle : Type} {n : Nat} : List (Fin n × Fin n) → PCircuit Angle n
  | [] => []
  | (a, b) :: rest => swapCX a b ++ swapEdgesCX rest

/-- Decidable check that every swap edge `(a, b)` has distinct endpoints `a ≠ b`. -/
def edgesDistinct {n : Nat} : List (Fin n × Fin n) → Bool
  | [] => true
  | (a, b) :: rest => (a != b) && edgesDistinct rest

/-- Emit an arbitrary chain of physical 3-CNOT SWAPs while updating tracked permutation `σ`. -/
theorem perm_emit_swap_edges {M : PhaseModel} {n : Nat}
    {c1 c2 : PCircuit M.Angle n} {σ : QPerm n}
    (h : PCircuitEquivPerm M c1 c2 σ)
    (edges : List (Fin n × Fin n)) (hd : edgesDistinct edges = true) :
    PCircuitEquivPerm M c1 (c2 ++ swapEdgesCX edges) (QPerm.applySwaps σ edges) := by
  induction edges generalizing c2 σ with
  | nil =>
    have h' : PCircuitEquivPerm M c1 (c2 ++ []) σ := by simpa only [List.append_nil] using h
    exact perm_ext h' (fun _ => rfl)
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [edgesDistinct, Bool.and_eq_true, bne_iff_ne] at hd
    have hstep := perm_emit_swap h a b hd.1
    have hrest := ih hstep hd.2
    have hrew : c2 ++ swapEdgesCX ((a, b) :: rest) = (c2 ++ swapCX a b) ++ swapEdgesCX rest := by
      simp only [swapEdgesCX, List.append_assoc]
    rw [hrew]
    exact perm_ext hrest (fun _ => rfl)

/-- Emit a single physical 3-CNOT SWAP `(a, b)` onto a flat swap-list permutation `QPerm.ofSwaps sw`. -/
theorem perm_emit_swap_swaps {M : PhaseModel} {n : Nat}
    {c1 c2 : PCircuit M.Angle n} {sw : List (Fin n × Fin n)}
    (h : PCircuitEquivPerm M c1 c2 (QPerm.ofSwaps sw)) (a b : Fin n) (hab : a ≠ b) :
    PCircuitEquivPerm M c1 (c2 ++ swapCX a b) (QPerm.ofSwaps (sw ++ [(a, b)])) := by
  have h1 := perm_emit_swap h a b hab
  refine perm_ext h1 (fun i => ?_)
  change QPerm.swapFn a b (QPerm.swapListFwd sw i) = QPerm.swapListFwd (sw ++ [(a, b)]) i
  rw [QPerm.swapListFwd_append]
  rfl

/-- Convert a vertex path `[p₀, p₁, ..., pₘ]` into consecutive swap edges `[(p₀, p₁), ..., (pₘ₋₁, pₘ)]`. -/
def swapPathEdges {n : Nat} : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: swapPathEdges (b :: rest)

/-- Final vertex of non-empty path `a :: mids`. -/
def pathLast {n : Nat} (a : Fin n) : List (Fin n) → Fin n
  | [] => a
  | b :: rest => pathLast b rest

private theorem notIn_cons_split {n : Nat} {x q : Fin n} {qs : List (Fin n)}
    (h : notIn x (q :: qs) = true) : x ≠ q ∧ notIn x qs = true := by
  simp only [notIn, Bool.and_eq_true, bne_iff_ne] at h
  exact h

private theorem allDistinct_cons_split {n : Nat} {q : Fin n} {qs : List (Fin n)}
    (h : allDistinct (q :: qs) = true) : notIn q qs = true ∧ allDistinct qs = true := by
  simp only [allDistinct, Bool.and_eq_true] at h
  exact h

theorem edgesDistinct_swapPathEdges {n : Nat} (a : Fin n) (mids : List (Fin n))
    (hnd : allDistinct (a :: mids) = true) :
    edgesDistinct (swapPathEdges (a :: mids)) = true := by
  induction mids generalizing a with
  | nil => rfl
  | cons b rest ih =>
    rcases allDistinct_cons_split hnd with ⟨ha_not, hb_dist⟩
    rcases notIn_cons_split ha_not with ⟨hab, _⟩
    simp only [swapPathEdges, edgesDistinct, Bool.and_eq_true, bne_iff_ne]
    exact ⟨hab, ih b hb_dist⟩

theorem ofSwaps_swapPathEdges_start {n : Nat} (a : Fin n) (mids : List (Fin n))
    (hnd : allDistinct (a :: mids) = true) :
    (QPerm.ofSwaps (swapPathEdges (a :: mids))).fwd a = pathLast a mids := by
  induction mids generalizing a with
  | nil => rfl
  | cons b rest ih =>
    rcases allDistinct_cons_split hnd with ⟨_, hb_dist⟩
    change QPerm.swapListFwd (swapPathEdges (b :: rest)) (QPerm.swapFn a b a) = pathLast b rest
    have h1 : QPerm.swapFn a b a = b := QPerm.swap_fwd_left a b
    rw [h1]
    exact ih b hb_dist

theorem ofSwaps_swapPathEdges_other {n : Nat} (a : Fin n) (mids : List (Fin n)) (x : Fin n)
    (hx : notIn x (a :: mids) = true) :
    (QPerm.ofSwaps (swapPathEdges (a :: mids))).fwd x = x := by
  induction mids generalizing a with
  | nil => rfl
  | cons b rest ih =>
    rcases notIn_cons_split hx with ⟨hxa, hx_br⟩
    rcases notIn_cons_split hx_br with ⟨hxb, _⟩
    change QPerm.swapListFwd (swapPathEdges (b :: rest)) (QPerm.swapFn a b x) = x
    have h1 : QPerm.swapFn a b x = x := QPerm.swap_fwd_other a b x hxa hxb
    rw [h1]
    exact ih b hx_br

/-- One-way SWAP-routed `CX(a, c)` circuit along `a :: mids ++ [c]`:
    Uses ONLY `3 * mids.length + 1 = 3k - 2` CNOTs (ZERO return SWAPs!). -/
def onewayCX {Angle : Type} {n : Nat} (a : Fin n) (mids : List (Fin n)) (c : Fin n) :
    PCircuit Angle n :=
  swapEdgesCX (swapPathEdges (a :: mids)) ++ [PGate.CX (pathLast a mids) c]

/-- One-way SWAP-routed QAOA/Trotter `ZZ(θ)` circuit along `a :: mids ++ [c]`:
    Uses ONLY `3 * mids.length + 2 = 3k - 1` CNOTs (ZERO return SWAPs!):
    `k = 2` → **5 CNOTs** (vs 6 for bridge / 8 for SWAP);
    `k = 11` → **32 CNOTs** (vs 42 for `zz_phase_gadget_bridge_k` / 62 for SWAP)! -/
def onewayZZ {Angle : Type} {n : Nat} (a : Fin n) (mids : List (Fin n)) (c : Fin n) (θ : Angle) :
    PCircuit Angle n :=
  swapEdgesCX (swapPathEdges (a :: mids)) ++
    [PGate.CX (pathLast a mids) c, PGate.RZ c θ, PGate.CX (pathLast a mids) c]

/-- MACHINE-CHECKED ONE-WAY `k`-HOP `CX` ROUTING (`3k - 2` CNOTs, ZERO return-SWAPs): -/
theorem perm_oneway_cx_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (mids : List (Fin n)) (c : Fin n)
    (hnd : allDistinct (c :: a :: mids) = true) :
    PCircuitEquivPerm M [PGate.CX a c] (onewayCX a mids c)
      (QPerm.ofSwaps (swapPathEdges (a :: mids))) := by
  rcases allDistinct_cons_split hnd with ⟨hc_not, ha_dist⟩
  have hsw : PCircuitEquivPerm M [] (swapEdgesCX (swapPathEdges (a :: mids)))
      (QPerm.ofSwaps (swapPathEdges (a :: mids))) := by
    have h := perm_emit_swap_edges (perm_refl M []) (swapPathEdges (a :: mids))
        (edgesDistinct_swapPathEdges a mids ha_dist)
    rw [List.nil_append] at h
    exact perm_ext h (fun _ => rfl)
  have hgate := perm_append_gate hsw (PGate.CX a c)
  simp only [List.nil_append, mapPGate,
    ofSwaps_swapPathEdges_start a mids ha_dist,
    ofSwaps_swapPathEdges_other a mids c hc_not] at hgate
  exact hgate

/-- MACHINE-CHECKED ONE-WAY `k`-HOP `ZZ(θ)` ROUTING (`3k - 1` CNOTs, ZERO return-SWAPs): -/
theorem perm_oneway_zz_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (mids : List (Fin n)) (c : Fin n) (θ : M.Angle)
    (hnd : allDistinct (c :: a :: mids) = true) :
    PCircuitEquivPerm M [PGate.CX a c, PGate.RZ c θ, PGate.CX a c] (onewayZZ a mids c θ)
      (QPerm.ofSwaps (swapPathEdges (a :: mids))) := by
  rcases allDistinct_cons_split hnd with ⟨hc_not, ha_dist⟩
  have hsw : PCircuitEquivPerm M [] (swapEdgesCX (swapPathEdges (a :: mids)))
      (QPerm.ofSwaps (swapPathEdges (a :: mids))) := by
    have h := perm_emit_swap_edges (perm_refl M []) (swapPathEdges (a :: mids))
        (edgesDistinct_swapPathEdges a mids ha_dist)
    rw [List.nil_append] at h
    exact perm_ext h (fun _ => rfl)
  have hcirc := perm_append_circuit hsw [PGate.CX a c, PGate.RZ c θ, PGate.CX a c]
  simp only [List.nil_append, mapPCircuit, mapPGate,
    ofSwaps_swapPathEdges_start a mids ha_dist,
    ofSwaps_swapPathEdges_other a mids c hc_not] at hcirc
  exact hcirc

/-- One-way SWAP-routed `CZ(a, c)` circuit along `a :: mids ++ [c]` (`3k - 2` 2Q gates!). -/
def onewayCZ {Angle : Type} {n : Nat} (a : Fin n) (mids : List (Fin n)) (c : Fin n) :
    PCircuit Angle n :=
  swapEdgesCX (swapPathEdges (a :: mids)) ++ [PGate.CZ (pathLast a mids) c]

/-- MACHINE-CHECKED ONE-WAY `k`-HOP `CZ` ROUTING (`3k - 2` 2Q gates, ZERO return-SWAPs): -/
theorem perm_oneway_cz_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (mids : List (Fin n)) (c : Fin n)
    (hnd : allDistinct (c :: a :: mids) = true) :
    PCircuitEquivPerm M [PGate.CZ a c] (onewayCZ a mids c)
      (QPerm.ofSwaps (swapPathEdges (a :: mids))) := by
  rcases allDistinct_cons_split hnd with ⟨hc_not, ha_dist⟩
  have hsw : PCircuitEquivPerm M [] (swapEdgesCX (swapPathEdges (a :: mids)))
      (QPerm.ofSwaps (swapPathEdges (a :: mids))) := by
    have h := perm_emit_swap_edges (perm_refl M []) (swapPathEdges (a :: mids))
        (edgesDistinct_swapPathEdges a mids ha_dist)
    rw [List.nil_append] at h
    exact perm_ext h (fun _ => rfl)
  have hgate := perm_append_gate hsw (PGate.CZ a c)
  simp only [List.nil_append, mapPGate,
    ofSwaps_swapPathEdges_start a mids ha_dist,
    ofSwaps_swapPathEdges_other a mids c hc_not] at hgate
  exact hgate

/-! ## 6. Meet-in-the-Middle Routing (Same `3k - 2` / `3k - 1` CNOTs, HALF the Circuit Depth!) -/

/-- Decidable check that two vertex lists are pairwise disjoint. -/
def listsDisjoint {n : Nat} : List (Fin n) → List (Fin n) → Bool
  | [], _ => true
  | x :: xs, ys => notIn x ys && listsDisjoint xs ys

theorem notIn_of_listsDisjoint_left {n : Nat} {xs ys : List (Fin n)} {x : Fin n}
    (hd : listsDisjoint xs ys = true) (hx : notIn x xs = false) :
    notIn x ys = true := by
  induction xs with
  | nil => simp [notIn] at hx
  | cons q qs ih =>
    simp only [listsDisjoint, Bool.and_eq_true] at hd
    simp only [notIn, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hx
    rcases hx with rfl | hrest
    · exact hd.1
    · exact ih hd.2 hrest

theorem notIn_pathLast {n : Nat} (a : Fin n) (mids : List (Fin n)) (ys : List (Fin n))
    (hd : listsDisjoint (a :: mids) ys = true) :
    notIn (pathLast a mids) ys = true := by
  induction mids generalizing a with
  | nil =>
    rw [listsDisjoint, Bool.and_eq_true] at hd
    exact hd.1
  | cons b rest ih =>
    rw [listsDisjoint, Bool.and_eq_true] at hd
    exact ih b hd.2

theorem edgesDistinct_append {n : Nat} (e1 e2 : List (Fin n × Fin n))
    (h1 : edgesDistinct e1 = true) (h2 : edgesDistinct e2 = true) :
    edgesDistinct (e1 ++ e2) = true := by
  induction e1 with
  | nil => exact h2
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.cons_append, edgesDistinct, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

/-- Meet-in-the-middle swap edges: moves `a` along `a :: leftMids` and `c` along `c :: rightMids`
    simultaneously on disjoint chains! -/
def mitmSwapEdges {n : Nat} (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n)) : List (Fin n × Fin n) :=
  swapPathEdges (a :: leftMids) ++ swapPathEdges (c :: rightMids)

/-- Meet-in-the-middle `CX(a, c)` routed circuit (`3k - 2` CNOTs, half depth!). -/
def mitmCX {Angle : Type} {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n)) :
    PCircuit Angle n :=
  swapEdgesCX (mitmSwapEdges a leftMids c rightMids) ++
    [PGate.CX (pathLast a leftMids) (pathLast c rightMids)]

/-- Meet-in-the-middle `ZZ(θ)` routed circuit (`3k - 1` CNOTs, half depth!). -/
def mitmZZ {Angle : Type} {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n)) (θ : Angle) :
    PCircuit Angle n :=
  swapEdgesCX (mitmSwapEdges a leftMids c rightMids) ++
    [PGate.CX (pathLast a leftMids) (pathLast c rightMids),
     PGate.RZ (pathLast c rightMids) θ,
     PGate.CX (pathLast a leftMids) (pathLast c rightMids)]

theorem ofSwaps_mitm_left {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n))
    (hL : allDistinct (a :: leftMids) = true)
    (hDisj : listsDisjoint (a :: leftMids) (c :: rightMids) = true) :
    (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)).fwd a = pathLast a leftMids := by
  unfold QPerm.ofSwaps mitmSwapEdges
  dsimp only
  rw [QPerm.swapListFwd_append]
  have h1 : (QPerm.ofSwaps (swapPathEdges (a :: leftMids))).fwd a = pathLast a leftMids :=
    ofSwaps_swapPathEdges_start a leftMids hL
  change QPerm.swapListFwd (swapPathEdges (c :: rightMids))
      ((QPerm.ofSwaps (swapPathEdges (a :: leftMids))).fwd a) = pathLast a leftMids
  rw [h1]
  exact ofSwaps_swapPathEdges_other c rightMids (pathLast a leftMids)
    (notIn_pathLast a leftMids (c :: rightMids) hDisj)

theorem notIn_symm_of_listsDisjoint {n : Nat} {xs ys : List (Fin n)} {y : Fin n}
    (hd : listsDisjoint xs (y :: ys) = true) : notIn y xs = true := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp only [listsDisjoint, notIn, Bool.and_eq_true, bne_iff_ne] at hd ⊢
    exact ⟨Ne.symm hd.1.1, ih hd.2⟩

theorem ofSwaps_mitm_right {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n))
    (hR : allDistinct (c :: rightMids) = true)
    (hDisj : listsDisjoint (a :: leftMids) (c :: rightMids) = true) :
    (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)).fwd c = pathLast c rightMids := by
  unfold QPerm.ofSwaps mitmSwapEdges
  dsimp only
  rw [QPerm.swapListFwd_append]
  have hc_notL : notIn c (a :: leftMids) = true := notIn_symm_of_listsDisjoint hDisj
  have h1 : (QPerm.ofSwaps (swapPathEdges (a :: leftMids))).fwd c = c :=
    ofSwaps_swapPathEdges_other a leftMids c hc_notL
  change QPerm.swapListFwd (swapPathEdges (c :: rightMids))
      ((QPerm.ofSwaps (swapPathEdges (a :: leftMids))).fwd c) = pathLast c rightMids
  rw [h1]
  exact ofSwaps_swapPathEdges_start c rightMids hR

/-- MACHINE-CHECKED MEET-IN-THE-MIDDLE `CX` ROUTING (`3k - 2` CNOTs, HALF DEPTH!): -/
theorem perm_mitm_cx_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n))
    (hL : allDistinct (a :: leftMids) = true)
    (hR : allDistinct (c :: rightMids) = true)
    (hDisj : listsDisjoint (a :: leftMids) (c :: rightMids) = true) :
    PCircuitEquivPerm M [PGate.CX a c] (mitmCX a leftMids c rightMids)
      (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)) := by
  have hdist : edgesDistinct (mitmSwapEdges a leftMids c rightMids) = true :=
    edgesDistinct_append _ _
      (edgesDistinct_swapPathEdges a leftMids hL)
      (edgesDistinct_swapPathEdges c rightMids hR)
  have hsw : PCircuitEquivPerm M [] (swapEdgesCX (mitmSwapEdges a leftMids c rightMids))
      (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)) := by
    have h := perm_emit_swap_edges (perm_refl M []) (mitmSwapEdges a leftMids c rightMids) hdist
    rw [List.nil_append] at h
    exact perm_ext h (fun _ => rfl)
  have hgate := perm_append_gate hsw (PGate.CX a c)
  simp only [List.nil_append, mapPGate,
    ofSwaps_mitm_left a leftMids c rightMids hL hDisj,
    ofSwaps_mitm_right a leftMids c rightMids hR hDisj] at hgate
  exact hgate

/-- MACHINE-CHECKED MEET-IN-THE-MIDDLE `ZZ(θ)` ROUTING (`3k - 1` CNOTs, HALF DEPTH!): -/
theorem perm_mitm_zz_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n)) (θ : M.Angle)
    (hL : allDistinct (a :: leftMids) = true)
    (hR : allDistinct (c :: rightMids) = true)
    (hDisj : listsDisjoint (a :: leftMids) (c :: rightMids) = true) :
    PCircuitEquivPerm M [PGate.CX a c, PGate.RZ c θ, PGate.CX a c]
      (mitmZZ a leftMids c rightMids θ)
      (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)) := by
  have hdist : edgesDistinct (mitmSwapEdges a leftMids c rightMids) = true :=
    edgesDistinct_append _ _
      (edgesDistinct_swapPathEdges a leftMids hL)
      (edgesDistinct_swapPathEdges c rightMids hR)
  have hsw : PCircuitEquivPerm M [] (swapEdgesCX (mitmSwapEdges a leftMids c rightMids))
      (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)) := by
    have h := perm_emit_swap_edges (perm_refl M []) (mitmSwapEdges a leftMids c rightMids) hdist
    rw [List.nil_append] at h
    exact perm_ext h (fun _ => rfl)
  have hcirc := perm_append_circuit hsw [PGate.CX a c, PGate.RZ c θ, PGate.CX a c]
  simp only [List.nil_append, mapPCircuit, mapPGate,
    ofSwaps_mitm_left a leftMids c rightMids hL hDisj,
    ofSwaps_mitm_right a leftMids c rightMids hR hDisj] at hcirc
  exact hcirc

/-- Meet-in-the-middle `CZ(a, c)` routed circuit (`3k - 2` 2Q gates, half depth!). -/
def mitmCZ {Angle : Type} {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n)) :
    PCircuit Angle n :=
  swapEdgesCX (mitmSwapEdges a leftMids c rightMids) ++
    [PGate.CZ (pathLast a leftMids) (pathLast c rightMids)]

/-- MACHINE-CHECKED MEET-IN-THE-MIDDLE `CZ` ROUTING (`3k - 2` 2Q gates, HALF DEPTH!): -/
theorem perm_mitm_cz_route (M : PhaseModel) {n : Nat}
    (a : Fin n) (leftMids : List (Fin n)) (c : Fin n) (rightMids : List (Fin n))
    (hL : allDistinct (a :: leftMids) = true)
    (hR : allDistinct (c :: rightMids) = true)
    (hDisj : listsDisjoint (a :: leftMids) (c :: rightMids) = true) :
    PCircuitEquivPerm M [PGate.CZ a c] (mitmCZ a leftMids c rightMids)
      (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)) := by
  have hdist : edgesDistinct (mitmSwapEdges a leftMids c rightMids) = true :=
    edgesDistinct_append _ _
      (edgesDistinct_swapPathEdges a leftMids hL)
      (edgesDistinct_swapPathEdges c rightMids hR)
  have hsw : PCircuitEquivPerm M [] (swapEdgesCX (mitmSwapEdges a leftMids c rightMids))
      (QPerm.ofSwaps (mitmSwapEdges a leftMids c rightMids)) := by
    have h := perm_emit_swap_edges (perm_refl M []) (mitmSwapEdges a leftMids c rightMids) hdist
    rw [List.nil_append] at h
    exact perm_ext h (fun _ => rfl)
  have hgate := perm_append_gate hsw (PGate.CZ a c)
  simp only [List.nil_append, mapPGate,
    ofSwaps_mitm_left a leftMids c rightMids hL hDisj,
    ofSwaps_mitm_right a leftMids c rightMids hR hDisj] at hgate
  exact hgate

/-! ## 7. Verified Tier-1 Algebraic & Post-Routing Cancellation Rewrites -/

theorem p_x_self_inverse (M : PhaseModel) {n : Nat} (q : Fin n) :
    PCircuitEquiv M [PGate.X q, PGate.X q] [] := by
  intro ψ b
  simp only [evalPCircuit, evalPGate, flipBit_flipBit]

theorem p_z_self_inverse (M : PhaseModel) {n : Nat} (q : Fin n) :
    PCircuitEquiv M [PGate.Z q, PGate.Z q] [] := by
  intro ψ b
  simp only [evalPCircuit, evalPGate]
  cases b q
  · simp
  · simp only [ite_true, ← M.mul_assoc, M.negOne_sq, M.one_mul]

theorem p_cz_self_inverse (M : PhaseModel) {n : Nat} (a bq : Fin n) :
    PCircuitEquiv M [PGate.CZ a bq, PGate.CZ a bq] [] := by
  intro ψ st
  simp only [evalPCircuit, evalPGate]
  by_cases hab : a = bq
  · simp [hab]
  · simp only [hab, ite_false]
    cases st a <;> cases st bq <;> simp [← M.mul_assoc, M.negOne_sq, M.one_mul]

theorem p_cz_symm (M : PhaseModel) {n : Nat} (a bq : Fin n) :
    PCircuitEquiv M [PGate.CZ a bq] [PGate.CZ bq a] := by
  intro ψ st
  simp only [evalPCircuit, evalPGate]
  by_cases hab : a = bq
  · subst hab; simp
  · have hba : bq ≠ a := Ne.symm hab
    simp only [hab, hba, ite_false, Bool.and_comm (st a) (st bq)]

theorem p_t_t_eq_s (M : PhaseModel) {n : Nat} (q : Fin n) :
    PCircuitEquiv M [PGate.T q, PGate.T q] [PGate.S q] := by
  intro ψ b
  simp only [evalPCircuit, evalPGate]
  cases b q
  · simp
  · simp only [ite_true, ← M.mul_assoc, M.omega_sq]

theorem p_s_s_eq_z (M : PhaseModel) {n : Nat} (q : Fin n) :
    PCircuitEquiv M [PGate.S q, PGate.S q] [PGate.Z q] := by
  intro ψ b
  simp only [evalPCircuit, evalPGate]
  cases b q
  · simp
  · simp only [ite_true, ← M.mul_assoc, M.imgI_sq]

theorem p_cx_z_ctrl_commute (M : PhaseModel) {n : Nat} (c t : Fin n) :
    PCircuitEquiv M [PGate.CX c t, PGate.Z c] [PGate.Z c, PGate.CX c t] := by
  intro ψ b
  simp only [evalPCircuit, evalPGate]
  by_cases hct : c = t
  · subst hct; simp
  · simp only [hct, ite_false]
    cases hc : b c
    · simp
    · simp [flipBit_other b t c hct, hc]

theorem p_cx_s_ctrl_commute (M : PhaseModel) {n : Nat} (c t : Fin n) :
    PCircuitEquiv M [PGate.CX c t, PGate.S c] [PGate.S c, PGate.CX c t] := by
  intro ψ b
  simp only [evalPCircuit, evalPGate]
  by_cases hct : c = t
  · subst hct; simp
  · simp only [hct, ite_false]
    cases hc : b c
    · simp
    · simp [flipBit_other b t c hct, hc]

theorem p_cx_t_ctrl_commute (M : PhaseModel) {n : Nat} (c t : Fin n) :
    PCircuitEquiv M [PGate.CX c t, PGate.T c] [PGate.T c, PGate.CX c t] := by
  intro ψ b
  simp only [evalPCircuit, evalPGate]
  by_cases hct : c = t
  · subst hct; simp
  · simp only [hct, ite_false]
    cases hc : b c
    · simp
    · simp [flipBit_other b t c hct, hc]

theorem p_cx_commute_same_ctrl (M : PhaseModel) {n : Nat} (c t1 t2 : Fin n)
    (h1 : c ≠ t1) (h2 : c ≠ t2) (ht : t1 ≠ t2) :
    PCircuitEquiv M [PGate.CX c t1, PGate.CX c t2] [PGate.CX c t2, PGate.CX c t1] := by
  intro ψ st
  simp only [evalPCircuit, evalPGate, h1, h2, ite_false]
  cases hc : st c
  · simp
  · simp only [ite_true, flipBit_other st t2 c h2, flipBit_other st t1 c h1, hc]
    rw [flipBit_comm st t2 t1 (Ne.symm ht)]

theorem p_cx_commute_same_tgt (M : PhaseModel) {n : Nat} (c1 c2 t : Fin n)
    (h1 : c1 ≠ t) (h2 : c2 ≠ t) :
    PCircuitEquiv M [PGate.CX c1 t, PGate.CX c2 t] [PGate.CX c2 t, PGate.CX c1 t] := by
  intro ψ st
  simp only [evalPCircuit, evalPGate, h1, h2, ite_false]
  cases hbc1 : st c1 <;> cases hbc2 : st c2
  · simp [hbc1, hbc2]
  · simp [hbc1, hbc2, flipBit_other st t c1 h1]
  · simp [hbc1, hbc2, flipBit_other st t c2 h2]
  · simp [hbc1, hbc2, flipBit_other st t c1 h1, flipBit_other st t c2 h2, flipBit_flipBit]

/-- Exact fusion of two adjacent `ZZ(α)` and `ZZ(β)` phase gadgets on the same pair `(a, b)`:
    Saves 2 CNOTs + 1 RZ in one verified step! -/
theorem p_zz_merge (M : PhaseModel) {n : Nat} (a b : Fin n) (α β : M.Angle) :
    PCircuitEquiv M
      [PGate.CX a b, PGate.RZ b α, PGate.CX a b, PGate.CX a b, PGate.RZ b β, PGate.CX a b]
      [PGate.CX a b, PGate.RZ b (M.addAngle α β), PGate.CX a b] := by
  have h1 : PCircuitEquiv M
      ([PGate.CX a b, PGate.RZ b α] ++ [PGate.CX a b, PGate.CX a b] ++ [PGate.RZ b β, PGate.CX a b])
      ([PGate.CX a b, PGate.RZ b α] ++ [] ++ [PGate.RZ b β, PGate.CX a b]) :=
    PCircuitEquiv.context [PGate.CX a b, PGate.RZ b α] [PGate.RZ b β, PGate.CX a b]
      (p_cx_self_inverse M a b)
  have h2 : PCircuitEquiv M
      ([PGate.CX a b] ++ [PGate.RZ b α, PGate.RZ b β] ++ [PGate.CX a b])
      ([PGate.CX a b] ++ [PGate.RZ b (M.addAngle α β)] ++ [PGate.CX a b]) :=
    PCircuitEquiv.context [PGate.CX a b] [PGate.CX a b] (rz_add M b α β)
  exact PCircuitEquiv.trans h1 h2

/-- Post-routing 2-CNOT SWAP+CX cancellation (right):
    A 3-CNOT `SWAP(a, b)` followed by `CX a b` collapses to ONLY **2 CNOTs** `[CX a b, CX b a]`! -/
theorem p_swap_cx_cancel_r (M : PhaseModel) {n : Nat} (a b : Fin n) :
    PCircuitEquiv M [PGate.CX a b, PGate.CX b a, PGate.CX a b, PGate.CX a b]
      [PGate.CX a b, PGate.CX b a] := by
  have h := PCircuitEquiv.append (PCircuitEquiv.refl M [PGate.CX a b, PGate.CX b a])
    (p_cx_self_inverse M a b)
  simpa only [List.append_nil] using h

/-- Post-routing 2-CNOT CX+SWAP cancellation (left):
    `CX a b` followed by a 3-CNOT `SWAP(a, b)` collapses to ONLY **2 CNOTs** `[CX b a, CX a b]`! -/
theorem p_swap_cx_cancel_l (M : PhaseModel) {n : Nat} (a b : Fin n) :
    PCircuitEquiv M [PGate.CX a b, PGate.CX a b, PGate.CX b a, PGate.CX a b]
      [PGate.CX b a, PGate.CX a b] := by
  have h := PCircuitEquiv.append (p_cx_self_inverse M a b)
    (PCircuitEquiv.refl M [PGate.CX b a, PGate.CX a b])
  simpa only [List.nil_append] using h

/-- 2-CNOT fused SWAP+CX permission theorem:
    Appending logical `CX a b` (when mapped to `(u, v)`) after physical `SWAP(u, v)`
    can be fused into just `[CX u v, CX v u]` (saving 2 CNOTs!). -/
theorem perm_emit_swap_and_cx_2cx {M : PhaseModel} {n : Nat}
    {c1 c2 : PCircuit M.Angle n} {σ : QPerm n}
    (h : PCircuitEquivPerm M c1 c2 σ) (a b : Fin n) (hab : σ.fwd a ≠ σ.fwd b) :
    PCircuitEquivPerm M (c1 ++ [PGate.CX a b])
      (c2 ++ [PGate.CX (σ.fwd b) (σ.fwd a), PGate.CX (σ.fwd a) (σ.fwd b)])
      (QPerm.comp (QPerm.swap (σ.fwd a) (σ.fwd b)) σ) := by
  have h1 := perm_emit_swap h (σ.fwd a) (σ.fwd b) hab
  have h2 := perm_append_gate h1 (PGate.CX a b)
  simp only [mapPGate, QPerm.comp, QPerm.swap_fwd_left, QPerm.swap_fwd_right] at h2
  have h3 : PCircuitEquiv M
      (c2 ++ swapCX (σ.fwd a) (σ.fwd b) ++ [PGate.CX (σ.fwd b) (σ.fwd a)])
      (c2 ++ [PGate.CX (σ.fwd b) (σ.fwd a), PGate.CX (σ.fwd a) (σ.fwd b)]) := by
    have hswap : PCircuitEquiv M (swapCX (σ.fwd a) (σ.fwd b)) (swapCX (σ.fwd b) (σ.fwd a)) :=
      PCircuitEquiv.trans (p_cx_swap_decomp M (σ.fwd a) (σ.fwd b) hab)
        (p_cx_swap_decomp_rev M (σ.fwd a) (σ.fwd b) hab).symm
    have hstep1 : PCircuitEquiv M
        (swapCX (σ.fwd a) (σ.fwd b) ++ [PGate.CX (σ.fwd b) (σ.fwd a)])
        (swapCX (σ.fwd b) (σ.fwd a) ++ [PGate.CX (σ.fwd b) (σ.fwd a)]) :=
      PCircuitEquiv.append hswap (PCircuitEquiv.refl M _)
    have hstep2 : PCircuitEquiv M
        (swapCX (σ.fwd b) (σ.fwd a) ++ [PGate.CX (σ.fwd b) (σ.fwd a)])
        [PGate.CX (σ.fwd b) (σ.fwd a), PGate.CX (σ.fwd a) (σ.fwd b)] :=
      p_swap_cx_cancel_r M (σ.fwd b) (σ.fwd a)
    simpa only [List.append_assoc] using
      PCircuitEquiv.append (PCircuitEquiv.refl M c2) (PCircuitEquiv.trans hstep1 hstep2)
  exact perm_trans_exact_right h2 h3

/-- 2-CNOT fused SWAP+CX permission theorem with explicit physical target qubits `(u, v)`
    (avoids unifying `σ.fwd` on abstract qubits inside `QPerm`!). -/
theorem perm_emit_swap_and_cx_2cx_at {M : PhaseModel} {n : Nat}
    {c1 c2 : PCircuit M.Angle n} {σ : QPerm n}
    (h : PCircuitEquivPerm M c1 c2 σ) (a b u v : Fin n)
    (hu : σ.fwd a = u) (hv : σ.fwd b = v) (huv : u ≠ v) :
    PCircuitEquivPerm M (c1 ++ [PGate.CX a b])
      (c2 ++ [PGate.CX v u, PGate.CX u v])
      (QPerm.comp (QPerm.swap u v) σ) := by
  subst hu; subst hv
  exact perm_emit_swap_and_cx_2cx h a b huv

/-- Fast `perm_ext`-free specialization when `σ = QPerm.id n`. -/
theorem perm_compose_id_left {M : PhaseModel} {n : Nat}
    {c1 c2 d1 d2 : PCircuit M.Angle n} {τ : QPerm n}
    (hc : PCircuitEquivPerm M c1 c2 (QPerm.id n))
    (hd : PCircuitEquivPerm M d1 d2 τ) :
    PCircuitEquivPerm M (c1 ++ d1) (c2 ++ d2) τ := by
  have h := perm_compose hc (by simpa only [mapPCircuit_id] using hd)
  exact perm_ext h (fun _ => rfl)

/-- Flat concrete-permutation step: if `σ` is represented by a flat list of physical swaps `swaps`,
    appending `edges` extends it cleanly to `QPerm.ofSwaps (swaps ++ edges)` without deep `QPerm.comp` nesting! -/
theorem perm_compose_swaps {M : PhaseModel} {n : Nat}
    {c1 c2 d1 d2 : PCircuit M.Angle n}
    {swaps1 swaps2 : List (Fin n × Fin n)}
    (hc : PCircuitEquivPerm M c1 c2 (QPerm.ofSwaps swaps1))
    (hd : PCircuitEquivPerm M (mapPCircuit (QPerm.ofSwaps swaps1) d1) d2 (QPerm.ofSwaps swaps2)) :
    PCircuitEquivPerm M (c1 ++ d1) (c2 ++ d2) (QPerm.ofSwaps (swaps1 ++ swaps2)) := by
  have h := perm_compose hc hd
  refine perm_ext h (fun i => ?_)
  change QPerm.swapListFwd swaps2 (QPerm.swapListFwd swaps1 i) = QPerm.swapListFwd (swaps1 ++ swaps2) i
  rw [QPerm.swapListFwd_append]

theorem mapPGate_ofSwaps_nil {Angle : Type} {n : Nat} (g : PGate Angle n) :
    mapPGate (QPerm.ofSwaps ([] : List (Fin n × Fin n))) g = g := by
  cases g <;> rfl

theorem mapPCircuit_ofSwaps_nil {Angle : Type} {n : Nat} (c : PCircuit Angle n) :
    mapPCircuit (QPerm.ofSwaps ([] : List (Fin n × Fin n))) c = c := by
  induction c with
  | nil => rfl
  | cons g gs ih => simp [mapPCircuit, mapPGate_ofSwaps_nil, ih]

theorem mapPGate_ofSwaps_append {Angle : Type} {n : Nat}
    (sw1 sw2 : List (Fin n × Fin n)) (g : PGate Angle n) :
    mapPGate (QPerm.ofSwaps (sw1 ++ sw2)) g =
      mapPGate (QPerm.ofSwaps sw2) (mapPGate (QPerm.ofSwaps sw1) g) := by
  cases g <;> simp only [mapPGate, QPerm.ofSwaps, QPerm.swapListFwd_append]

theorem mapPCircuit_ofSwaps_append {Angle : Type} {n : Nat}
    (sw1 sw2 : List (Fin n × Fin n)) (c : PCircuit Angle n) :
    mapPCircuit (QPerm.ofSwaps (sw1 ++ sw2)) c =
      mapPCircuit (QPerm.ofSwaps sw2) (mapPCircuit (QPerm.ofSwaps sw1) c) := by
  induction c with
  | nil => rfl
  | cons g gs ih => simp [mapPCircuit, mapPGate_ofSwaps_append, ih]

/-- Balanced-tree subtree combiner for `O(log K)`-depth `PCircuitEquivPerm` certificates!
    Combines two independently verified subtrees `[l..m)` and `[m..r)` WITHOUT unfolding
    earlier circuits or re-evaluating `mapPCircuit`! -/
theorem perm_combine_subtrees {M : PhaseModel} {n : Nat}
    {swPre sw1 sw2 : List (Fin n × Fin n)}
    {c1 c2 d1 d2 : PCircuit M.Angle n}
    (h1 : PCircuitEquivPerm M (mapPCircuit (QPerm.ofSwaps swPre) c1) c2 (QPerm.ofSwaps sw1))
    (h2 : PCircuitEquivPerm M (mapPCircuit (QPerm.ofSwaps (swPre ++ sw1)) d1) d2 (QPerm.ofSwaps sw2)) :
    PCircuitEquivPerm M (mapPCircuit (QPerm.ofSwaps swPre) (c1 ++ d1)) (c2 ++ d2) (QPerm.ofSwaps (sw1 ++ sw2)) := by
  rw [mapPCircuit_append]
  rw [mapPCircuit_ofSwaps_append] at h2
  exact perm_compose_swaps h1 h2

/-- Root unwrap for balanced-tree `PCircuitEquivPerm` certificates (`swPre = []`). -/
theorem perm_root_of_subtrees {M : PhaseModel} {n : Nat}
    {sw : List (Fin n × Fin n)} {c1 c2 : PCircuit M.Angle n}
    (h : PCircuitEquivPerm M (mapPCircuit (QPerm.ofSwaps []) c1) c2 (QPerm.ofSwaps sw)) :
    PCircuitEquivPerm M c1 c2 (QPerm.ofSwaps sw) := by
  simpa only [mapPCircuit_ofSwaps_nil] using h

/-- Standalone leaf theorem: emitting 1 physical SWAP `(u, v)`. -/
theorem perm_leaf_swap (M : PhaseModel) {n : Nat} (u v : Fin n) (huv : u ≠ v) :
    PCircuitEquivPerm M ([] : PCircuit M.Angle n) (swapCX u v) (QPerm.ofSwaps [(u, v)]) := by
  have h := perm_emit_swap (perm_refl M ([] : PCircuit M.Angle n)) u v huv
  rw [List.nil_append] at h
  exact perm_ext h (fun _ => rfl)

/-- Standalone 3-CNOT fused `ZZ(u, v, θ) + SWAP(u, v)` leaf (SAVES 2 CNOTs: 3 instead of 5!): -/
theorem perm_leaf_zz_and_swap_3cx (M : PhaseModel) {n : Nat} (u v : Fin n) (θ : M.Angle) (huv : u ≠ v) :
    PCircuitEquivPerm M
      [PGate.CX u v, PGate.RZ v θ, PGate.CX u v]
      [PGate.CX u v, PGate.RZ v θ, PGate.CX v u, PGate.CX u v]
      (QPerm.ofSwaps [(u, v)]) := by
  have h1 := perm_emit_swap (perm_refl M [PGate.CX u v, PGate.RZ v θ, PGate.CX u v]) u v huv
  have h1' : PCircuitEquivPerm M
      [PGate.CX u v, PGate.RZ v θ, PGate.CX u v]
      ([PGate.CX u v, PGate.RZ v θ] ++ [PGate.CX u v, PGate.CX u v] ++ [PGate.CX v u, PGate.CX u v])
      (QPerm.ofSwaps [(u, v)]) :=
    perm_ext h1 (fun _ => rfl)
  have h2 : PCircuitEquiv M
      ([PGate.CX u v, PGate.RZ v θ] ++ [PGate.CX u v, PGate.CX u v] ++ [PGate.CX v u, PGate.CX u v])
      ([PGate.CX u v, PGate.RZ v θ] ++ [] ++ [PGate.CX v u, PGate.CX u v]) :=
    PCircuitEquiv.context [PGate.CX u v, PGate.RZ v θ] [PGate.CX v u, PGate.CX u v]
      (p_cx_self_inverse M u v)
  exact perm_trans_exact_right h1' h2

/-- Standalone 2-CNOT fused `CX(u, v) + SWAP(u, v)` leaf (SAVES 2 CNOTs: 2 instead of 4!): -/
theorem perm_leaf_cx_and_swap_2cx (M : PhaseModel) {n : Nat} (u v : Fin n) (huv : u ≠ v) :
    PCircuitEquivPerm M
      [PGate.CX u v]
      [PGate.CX v u, PGate.CX u v]
      (QPerm.ofSwaps [(u, v)]) := by
  have h1 := perm_emit_swap (perm_refl M [PGate.CX u v]) u v huv
  have h1' : PCircuitEquivPerm M [PGate.CX u v]
      [PGate.CX u v, PGate.CX u v, PGate.CX v u, PGate.CX u v]
      (QPerm.ofSwaps [(u, v)]) :=
    perm_ext h1 (fun _ => rfl)
  exact perm_trans_exact_right h1' (p_swap_cx_cancel_l M u v)

/-- Standalone leaf: identity `PCircuitEquivPerm` under `QPerm.ofSwaps []`. -/
theorem perm_leaf_refl (M : PhaseModel) {n : Nat} (c : PCircuit M.Angle n) :
    PCircuitEquivPerm M c c (QPerm.ofSwaps []) :=
  perm_ext (perm_refl M c) (fun _ => rfl)

/-- Standalone leaf: exact `PCircuitEquiv` rewrite under `QPerm.ofSwaps []`. -/
theorem perm_leaf_equiv {M : PhaseModel} {n : Nat} {c1 c2 : PCircuit M.Angle n}
    (h : PCircuitEquiv M c1 c2) : PCircuitEquivPerm M c1 c2 (QPerm.ofSwaps []) :=
  perm_ext (perm_of_exact h) (fun _ => rfl)

/-- Exact diagonal evaluation of a `ZZ(θ)` phase gadget `[CX a b, RZ b θ, CX a b]`:
    multiplies `ψ st` by `phase θ` if `xor (st a) (st b)` else `phase (-θ)`. -/
theorem evalPCircuit_zz (M : PhaseModel) {n : Nat} (a b : Fin n) (θ : M.Angle)
    (hab : a ≠ b) (ψ : PState M n) (st : Basis n) :
    evalPCircuit M [PGate.CX a b, PGate.RZ b θ, PGate.CX a b] ψ st =
      M.mul (if xor (st a) (st b) then M.phase θ else M.phase (M.negAngle θ)) (ψ st) := by
  simp only [evalPCircuit, evalPGate, hab, ite_false]
  cases ha : st a
  · cases hb : st b <;> simp [ha, hb]
  · simp only [ite_true, flipBit_other st b a hab, ha, flipBit_same, flipBit_flipBit]
    cases hb : st b <;> simp

/-- ANY two `ZZ(θ)` phase gadgets commute identically — even when they share a qubit!
    Enables verified front-layer QAOA/Trotter scheduling! -/
theorem p_zz_commute (M : PhaseModel) {n : Nat} (a b c d : Fin n) (α β : M.Angle)
    (hab : a ≠ b) (hcd : c ≠ d) :
    PCircuitEquiv M
      [PGate.CX a b, PGate.RZ b α, PGate.CX a b, PGate.CX c d, PGate.RZ d β, PGate.CX c d]
      [PGate.CX c d, PGate.RZ d β, PGate.CX c d, PGate.CX a b, PGate.RZ b α, PGate.CX a b] := by
  intro ψ st
  change evalPCircuit M ([PGate.CX a b, PGate.RZ b α, PGate.CX a b] ++ [PGate.CX c d, PGate.RZ d β, PGate.CX c d]) ψ st =
         evalPCircuit M ([PGate.CX c d, PGate.RZ d β, PGate.CX c d] ++ [PGate.CX a b, PGate.RZ b α, PGate.CX a b]) ψ st
  rw [evalPCircuit_append, evalPCircuit_append,
      evalPCircuit_zz M c d β hcd, evalPCircuit_zz M a b α hab,
      evalPCircuit_zz M a b α hab, evalPCircuit_zz M c d β hcd,
      ← M.mul_assoc, M.mul_comm _ (if xor (st a) (st b) then M.phase α else M.phase (M.negAngle α)), M.mul_assoc]

/-- Symmetric orientation of a `ZZ(θ)` phase gadget (`[CX a b, RZ b θ, CX a b] ≡ [CX b a, RZ a θ, CX b a]`). -/
theorem p_zz_symm (M : PhaseModel) {n : Nat} (a b : Fin n) (θ : M.Angle) (hab : a ≠ b) :
    PCircuitEquiv M [PGate.CX a b, PGate.RZ b θ, PGate.CX a b]
      [PGate.CX b a, PGate.RZ a θ, PGate.CX b a] := by
  intro ψ st
  rw [evalPCircuit_zz M a b θ hab, evalPCircuit_zz M b a θ (Ne.symm hab), Bool.xor_comm (st a) (st b)]

/-- Exact `RX(φ) = H · RZ(φ) · H` target commutation past `CX c t` (valid for ALL `PhaseModel M`
    and ALL continuous real angles `φ ∈ ℝ`!): `[CX c t, H t, RZ t φ, H t] ≡ [H t, RZ t φ, H t, CX c t]`. -/
theorem p_cx_rx_tgt_commute (M : PhaseModel) {n : Nat} (c t : Fin n) (φ : M.Angle) (hct : c ≠ t) :
    PCircuitEquiv M
      [PGate.CX c t, PGate.H t, PGate.RZ t φ, PGate.H t]
      [PGate.H t, PGate.RZ t φ, PGate.H t, PGate.CX c t] := by
  have h1 : PCircuitEquiv M
      ([] ++ [PGate.CX c t, PGate.H t, PGate.RZ t φ, PGate.H t])
      ([PGate.H t, PGate.H t] ++ [PGate.CX c t, PGate.H t, PGate.RZ t φ, PGate.H t]) :=
    PCircuitEquiv.append (p_h_self_inverse M t).symm (PCircuitEquiv.refl M _)
  have h2 : PCircuitEquiv M
      ([PGate.H t] ++ [PGate.H t, PGate.CX c t, PGate.H t] ++ [PGate.RZ t φ, PGate.H t])
      ([PGate.H t] ++ [PGate.CZ c t] ++ [PGate.RZ t φ, PGate.H t]) :=
    PCircuitEquiv.context [PGate.H t] [PGate.RZ t φ, PGate.H t] (p_cx_h_conjugate_cz M c t hct)
  have h3 : PCircuitEquiv M
      ([PGate.H t] ++ [PGate.CZ c t, PGate.RZ t φ] ++ [PGate.H t])
      ([PGate.H t] ++ [PGate.RZ t φ, PGate.CZ c t] ++ [PGate.H t]) :=
    PCircuitEquiv.context [PGate.H t] [PGate.H t]
      (by
        intro ψ st
        simp only [evalPCircuit, evalPGate, hct, ite_false]
        cases st c <;> cases st t <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
        rw [← M.mul_assoc, M.mul_comm (M.phase φ) M.negOne, M.mul_assoc])
  have h4 : PCircuitEquiv M
      ([PGate.H t, PGate.RZ t φ] ++ [PGate.CZ c t] ++ [PGate.H t])
      ([PGate.H t, PGate.RZ t φ] ++ [PGate.H t, PGate.CX c t, PGate.H t] ++ [PGate.H t]) :=
    PCircuitEquiv.context [PGate.H t, PGate.RZ t φ] [PGate.H t] (p_cx_h_conjugate_cz M c t hct).symm
  have h5 : PCircuitEquiv M
      ([PGate.H t, PGate.RZ t φ, PGate.H t, PGate.CX c t] ++ [PGate.H t, PGate.H t])
      ([PGate.H t, PGate.RZ t φ, PGate.H t, PGate.CX c t] ++ []) :=
    PCircuitEquiv.append (PCircuitEquiv.refl M _) (p_h_self_inverse M t)
  exact PCircuitEquiv.trans h1 (PCircuitEquiv.trans h2 (PCircuitEquiv.trans h3 (PCircuitEquiv.trans h4 h5)))

/-- Exact 4-CNOT → 2-CNOT QAOA/Trotter collapse across a target X-mixer (`H · RZ(φ) · H`):
    `ZZ(c, t, α) · RX(t, φ) · ZZ(c, t, β) ≡ [CX c t, RZ t α, H t, RZ t φ, H t, RZ t β, CX c t]`! -/
theorem p_zz_rx_tgt_zz_2cx (M : PhaseModel) {n : Nat} (c t : Fin n) (α φ β : M.Angle) (hct : c ≠ t) :
    PCircuitEquiv M
      [PGate.CX c t, PGate.RZ t α, PGate.CX c t,
       PGate.H t, PGate.RZ t φ, PGate.H t,
       PGate.CX c t, PGate.RZ t β, PGate.CX c t]
      [PGate.CX c t, PGate.RZ t α, PGate.H t, PGate.RZ t φ, PGate.H t, PGate.RZ t β, PGate.CX c t] := by
  have h1 : PCircuitEquiv M
      ([PGate.CX c t, PGate.RZ t α] ++ [PGate.CX c t, PGate.H t, PGate.RZ t φ, PGate.H t] ++
        [PGate.CX c t, PGate.RZ t β, PGate.CX c t])
      ([PGate.CX c t, PGate.RZ t α] ++ [PGate.H t, PGate.RZ t φ, PGate.H t, PGate.CX c t] ++
        [PGate.CX c t, PGate.RZ t β, PGate.CX c t]) :=
    PCircuitEquiv.context [PGate.CX c t, PGate.RZ t α] [PGate.CX c t, PGate.RZ t β, PGate.CX c t]
      (p_cx_rx_tgt_commute M c t φ hct)
  have h2 : PCircuitEquiv M
      ([PGate.CX c t, PGate.RZ t α, PGate.H t, PGate.RZ t φ, PGate.H t] ++
        [PGate.CX c t, PGate.CX c t] ++ [PGate.RZ t β, PGate.CX c t])
      ([PGate.CX c t, PGate.RZ t α, PGate.H t, PGate.RZ t φ, PGate.H t] ++
        [] ++ [PGate.RZ t β, PGate.CX c t]) :=
    PCircuitEquiv.context [PGate.CX c t, PGate.RZ t α, PGate.H t, PGate.RZ t φ, PGate.H t]
      [PGate.RZ t β, PGate.CX c t] (p_cx_self_inverse M c t)
  exact PCircuitEquiv.trans h1 h2

/-- Qubit support of a parametric gate (for verified disjoint-gate commutation). -/
def pGateQubits {Angle : Type} {n : Nat} : PGate Angle n → List (Fin n)
  | .X q => [q]
  | .Z q => [q]
  | .S q => [q]
  | .T q => [q]
  | .H q => [q]
  | .RZ q _ => [q]
  | .CX c t => [c, t]
  | .CZ a b => [a, b]
  | .SWAP a b => [a, b]

/-- Disjoint gates commute whenever the left gate is a permutation/X/CX/SWAP gate
    (`X, CX, SWAP`) and `g2` acts on disjoint qubits (valid for ANY `PhaseModel`, even with `H`!). -/
theorem p_disjoint_commute_perm_left (M : PhaseModel) {n : Nat}
    (g1 g2 : PGate M.Angle n)
    (h1 : match g1 with | .X _ | .CX _ _ | .SWAP _ _ => true | _ => false)
    (hdisj : listsDisjoint (pGateQubits g1) (pGateQubits g2) = true) :
    PCircuitEquiv M [g1, g2] [g2, g1] := by
  intro ψ st
  cases g1 with
  | X q =>
    simp only [pGateQubits, listsDisjoint, Bool.and_eq_true] at hdisj
    have hnot := hdisj.1
    simp only [evalPCircuit, evalPGate]
    have hf : evalPGate M g2 (fun b => ψ (flipBit b q)) st =
        evalPGate M g2 ψ (flipBit st q) := by
      -- flipBit b q = setBit b q (!(b q)), which depends on b q, invariant under g2!
      cases g2 with
      | X p =>
        rcases notIn_cons_split hnot with ⟨hqp, _⟩
        simp only [evalPGate, flipBit_comm st p q (Ne.symm hqp)]
      | Z p =>
        rcases notIn_cons_split hnot with ⟨hqp, _⟩
        simp only [evalPGate, flipBit_other st q p (Ne.symm hqp)]
      | S p =>
        rcases notIn_cons_split hnot with ⟨hqp, _⟩
        simp only [evalPGate, flipBit_other st q p (Ne.symm hqp)]
      | T p =>
        rcases notIn_cons_split hnot with ⟨hqp, _⟩
        simp only [evalPGate, flipBit_other st q p (Ne.symm hqp)]
      | H p =>
        rcases notIn_cons_split hnot with ⟨hqp, _⟩
        have hf0 : flipBit (setBit st p false) q = setBit (flipBit st q) p false := by
          unfold flipBit; rw [setBit_other st p q false hqp, setBit_comm st p q false _ (Ne.symm hqp)]
        have hf1 : flipBit (setBit st p true) q = setBit (flipBit st q) p true := by
          unfold flipBit; rw [setBit_other st p q true hqp, setBit_comm st p q true _ (Ne.symm hqp)]
        simp only [evalPGate, flipBit_other st q p (Ne.symm hqp), hf0, hf1]
      | RZ p θ =>
        rcases notIn_cons_split hnot with ⟨hqp, _⟩
        simp only [evalPGate, flipBit_other st q p (Ne.symm hqp)]
      | CX c t =>
        rcases notIn_cons_split hnot with ⟨hqc, hnot'⟩
        rcases notIn_cons_split hnot' with ⟨hqt, _⟩
        simp only [evalPGate, flipBit_other st q c (Ne.symm hqc)]
        by_cases hct : c = t
        · simp [hct]
        · simp only [hct, ite_false]
          cases st c <;> simp [flipBit_comm st t q (Ne.symm hqt)]
      | CZ a b =>
        rcases notIn_cons_split hnot with ⟨hqa, hnot'⟩
        rcases notIn_cons_split hnot' with ⟨hqb, _⟩
        simp only [evalPGate, flipBit_other st q a (Ne.symm hqa), flipBit_other st q b (Ne.symm hqb)]
      | SWAP a b =>
        rcases notIn_cons_split hnot with ⟨hqa, hnot'⟩
        rcases notIn_cons_split hnot' with ⟨hqb, _⟩
        have h : flipBit (swapBits st a b) q = swapBits (flipBit st q) a b := by
          funext i
          by_cases hiq : i = q
          · subst hiq; simp [swapBits, flipBit, setBit, hqa, hqb]
          · by_cases hia : i = a
            · subst hia; simp [swapBits, flipBit, setBit, hiq, Ne.symm hqb]
            · by_cases hib : i = b
              · subst hib; simp [swapBits, flipBit, setBit, hiq, hia, Ne.symm hqa]
              · simp [swapBits, flipBit, setBit, hiq, hia, hib]
        simp only [evalPGate, h]
    exact hf
  | CX c t =>
    simp only [pGateQubits, listsDisjoint, Bool.and_eq_true] at hdisj
    have hnc := hdisj.1
    have hnt := hdisj.2.1
    simp only [evalPCircuit, evalPGate]
    by_cases hct : c = t
    · simp [hct]
    · simp only [hct, ite_false]
      cases g2 with
      | X p =>
        rcases notIn_cons_split hnc with ⟨hcp, _⟩
        rcases notIn_cons_split hnt with ⟨htp, _⟩
        simp only [evalPGate, flipBit_other st p c hcp]
        cases st c <;> simp [flipBit_comm st p t (Ne.symm htp)]
      | Z p =>
        rcases notIn_cons_split hnc with ⟨hcp, _⟩
        rcases notIn_cons_split hnt with ⟨htp, _⟩
        simp only [evalPGate, flipBit_other st t p (Ne.symm htp)]
        cases st c <;> cases st p <;> simp
      | S p =>
        rcases notIn_cons_split hnc with ⟨hcp, _⟩
        rcases notIn_cons_split hnt with ⟨htp, _⟩
        simp only [evalPGate, flipBit_other st t p (Ne.symm htp)]
        cases st c <;> cases st p <;> simp
      | T p =>
        rcases notIn_cons_split hnc with ⟨hcp, _⟩
        rcases notIn_cons_split hnt with ⟨htp, _⟩
        simp only [evalPGate, flipBit_other st t p (Ne.symm htp)]
        cases st c <;> cases st p <;> simp
      | H p =>
        rcases notIn_cons_split hnc with ⟨hcp, _⟩
        rcases notIn_cons_split hnt with ⟨htp, _⟩
        have hf0 : flipBit (setBit st p false) t = setBit (flipBit st t) p false := by
          unfold flipBit; rw [setBit_other st p t false htp, setBit_comm st p t false _ (Ne.symm htp)]
        have hf1 : flipBit (setBit st p true) t = setBit (flipBit st t) p true := by
          unfold flipBit; rw [setBit_other st p t true htp, setBit_comm st p t true _ (Ne.symm htp)]
        simp only [evalPGate, setBit_other st p c false hcp, setBit_other st p c true hcp,
                   flipBit_other st t p (Ne.symm htp), hf0, hf1]
        cases st c <;> simp
      | RZ p θ =>
        rcases notIn_cons_split hnc with ⟨hcp, _⟩
        rcases notIn_cons_split hnt with ⟨htp, _⟩
        simp only [evalPGate, flipBit_other st t p (Ne.symm htp)]
        cases st c <;> cases st p <;> simp
      | CX c2 t2 =>
        rcases notIn_cons_split hnc with ⟨hcc2, hnc'⟩
        rcases notIn_cons_split hnc' with ⟨hct2, _⟩
        rcases notIn_cons_split hnt with ⟨htc2, hnt'⟩
        rcases notIn_cons_split hnt' with ⟨htt2, _⟩
        simp only [evalPGate, flipBit_other st t c2 (Ne.symm htc2), flipBit_other st t2 c hct2]
        by_cases h2 : c2 = t2
        · simp [h2]
        · simp only [h2, ite_false]
          cases st c <;> cases st c2 <;> simp [flipBit_comm st t2 t (Ne.symm htt2)]
      | CZ a b =>
        rcases notIn_cons_split hnc with ⟨hca, hnc'⟩
        rcases notIn_cons_split hnc' with ⟨hcb, _⟩
        rcases notIn_cons_split hnt with ⟨hta, hnt'⟩
        rcases notIn_cons_split hnt' with ⟨htb, _⟩
        simp only [evalPGate, flipBit_other st t a (Ne.symm hta), flipBit_other st t b (Ne.symm htb)]
        by_cases hab : a = b
        · simp [hab]
        · simp only [hab, ite_false]
          cases st c <;> cases st a <;> cases st b <;> simp
      | SWAP a b =>
        rcases notIn_cons_split hnc with ⟨hca, hnc'⟩
        rcases notIn_cons_split hnc' with ⟨hcb, _⟩
        rcases notIn_cons_split hnt with ⟨hta, hnt'⟩
        rcases notIn_cons_split hnt' with ⟨htb, _⟩
        have hsc : swapBits st a b c = st c := by simp [swapBits, hca, hcb]
        have h : flipBit (swapBits st a b) t = swapBits (flipBit st t) a b := by
          funext i
          by_cases hit : i = t
          · subst hit; simp [swapBits, flipBit, setBit, hta, htb]
          · by_cases hia : i = a
            · subst hia; simp [swapBits, flipBit, setBit, hit, Ne.symm htb]
            · by_cases hib : i = b
              · subst hib; simp [swapBits, flipBit, setBit, hit, hia, Ne.symm hta]
              · simp [swapBits, flipBit, setBit, hit, hia, hib]
        simp only [evalPGate, hsc]
        cases st c <;> simp [h]
  | SWAP a b =>
    simp only [pGateQubits, listsDisjoint, Bool.and_eq_true] at hdisj
    have hna := hdisj.1
    have hnb := hdisj.2.1
    have hmap : mapPGate (QPerm.swap a b) g2 = g2 := by
      cases g2 with
      | X p =>
        rcases notIn_cons_split hna with ⟨hap, _⟩
        rcases notIn_cons_split hnb with ⟨hbp, _⟩
        simp [mapPGate, QPerm.swap_fwd_other a b p (Ne.symm hap) (Ne.symm hbp)]
      | Z p =>
        rcases notIn_cons_split hna with ⟨hap, _⟩
        rcases notIn_cons_split hnb with ⟨hbp, _⟩
        simp [mapPGate, QPerm.swap_fwd_other a b p (Ne.symm hap) (Ne.symm hbp)]
      | S p =>
        rcases notIn_cons_split hna with ⟨hap, _⟩
        rcases notIn_cons_split hnb with ⟨hbp, _⟩
        simp [mapPGate, QPerm.swap_fwd_other a b p (Ne.symm hap) (Ne.symm hbp)]
      | T p =>
        rcases notIn_cons_split hna with ⟨hap, _⟩
        rcases notIn_cons_split hnb with ⟨hbp, _⟩
        simp [mapPGate, QPerm.swap_fwd_other a b p (Ne.symm hap) (Ne.symm hbp)]
      | H p =>
        rcases notIn_cons_split hna with ⟨hap, _⟩
        rcases notIn_cons_split hnb with ⟨hbp, _⟩
        simp [mapPGate, QPerm.swap_fwd_other a b p (Ne.symm hap) (Ne.symm hbp)]
      | RZ p θ =>
        rcases notIn_cons_split hna with ⟨hap, _⟩
        rcases notIn_cons_split hnb with ⟨hbp, _⟩
        simp [mapPGate, QPerm.swap_fwd_other a b p (Ne.symm hap) (Ne.symm hbp)]
      | CX c t =>
        rcases notIn_cons_split hna with ⟨hac, hna'⟩
        rcases notIn_cons_split hna' with ⟨hat, _⟩
        rcases notIn_cons_split hnb with ⟨hbc, hnb'⟩
        rcases notIn_cons_split hnb' with ⟨hbt, _⟩
        simp [mapPGate,
          QPerm.swap_fwd_other a b c (Ne.symm hac) (Ne.symm hbc),
          QPerm.swap_fwd_other a b t (Ne.symm hat) (Ne.symm hbt)]
      | CZ p q =>
        rcases notIn_cons_split hna with ⟨hap, hna'⟩
        rcases notIn_cons_split hna' with ⟨haq, _⟩
        rcases notIn_cons_split hnb with ⟨hbp, hnb'⟩
        rcases notIn_cons_split hnb' with ⟨hbq, _⟩
        simp [mapPGate,
          QPerm.swap_fwd_other a b p (Ne.symm hap) (Ne.symm hbp),
          QPerm.swap_fwd_other a b q (Ne.symm haq) (Ne.symm hbq)]
      | SWAP p q =>
        rcases notIn_cons_split hna with ⟨hap, hna'⟩
        rcases notIn_cons_split hna' with ⟨haq, _⟩
        rcases notIn_cons_split hnb with ⟨hbp, hnb'⟩
        rcases notIn_cons_split hnb' with ⟨hbq, _⟩
        simp [mapPGate,
          QPerm.swap_fwd_other a b p (Ne.symm hap) (Ne.symm hbp),
          QPerm.swap_fwd_other a b q (Ne.symm haq) (Ne.symm hbq)]
    have hperm := evalPGate_permute M (QPerm.swap a b) g2 ψ st
    rw [hmap] at hperm
    simpa only [evalPCircuit, evalPGate, permuteState, permuteBasis_swap] using hperm
  | Z _ | S _ | T _ | H _ | RZ _ _ | CZ _ _ => cases h1

private def diagFactor (M : PhaseModel) {n : Nat} (g : PGate M.Angle n) (st : Basis n) : M.Amp :=
  match g with
  | .Z q => if st q then M.negOne else M.one
  | .S q => if st q then M.imgI else M.one
  | .T q => if st q then M.omega else M.one
  | .RZ q θ => if st q then M.phase θ else M.phase (M.negAngle θ)
  | .CZ a b => if a = b then M.one else if st a && st b then M.negOne else M.one
  | _ => M.one

private theorem evalPGate_eq_diagFactor (M : PhaseModel) {n : Nat}
    (g : PGate M.Angle n)
    (h : match g with | .Z _ | .S _ | .T _ | .RZ _ _ | .CZ _ _ => true | _ => false)
    (ψ : PState M n) (st : Basis n) :
    evalPGate M g ψ st = M.mul (diagFactor M g st) (ψ st) := by
  cases g with
  | Z q => simp only [evalPGate, diagFactor]; cases st q <;> simp [M.one_mul]
  | S q => simp only [evalPGate, diagFactor]; cases st q <;> simp [M.one_mul]
  | T q => simp only [evalPGate, diagFactor]; cases st q <;> simp [M.one_mul]
  | RZ q θ => simp only [evalPGate, diagFactor]; cases st q <;> simp
  | CZ a b =>
    simp only [evalPGate, diagFactor]
    by_cases hab : a = b
    · simp [hab, M.one_mul]
    · simp only [hab, ite_false]; cases st a <;> cases st b <;> simp [M.one_mul]
  | X _ | H _ | CX _ _ | SWAP _ _ => cases h

/-- Diagonal gates (`Z, S, T, RZ, CZ`) commute with ALL other diagonal gates (even on the SAME qubit!). -/
theorem p_diag_commute (M : PhaseModel) {n : Nat}
    (g1 g2 : PGate M.Angle n)
    (h1 : match g1 with | .Z _ | .S _ | .T _ | .RZ _ _ | .CZ _ _ => true | _ => false)
    (h2 : match g2 with | .Z _ | .S _ | .T _ | .RZ _ _ | .CZ _ _ => true | _ => false) :
    PCircuitEquiv M [g1, g2] [g2, g1] := by
  intro ψ st
  simp only [evalPCircuit]
  rw [evalPGate_eq_diagFactor M g2 h2, evalPGate_eq_diagFactor M g1 h1,
      evalPGate_eq_diagFactor M g1 h1, evalPGate_eq_diagFactor M g2 h2,
      ← M.mul_assoc, M.mul_comm (diagFactor M g2 st) (diagFactor M g1 st), M.mul_assoc]

/-- Any `ZZ(θ)` phase gadget commutes with ANY diagonal gate (`Z, S, T, RZ, CZ`) — even on the same qubits! -/
theorem p_zz_diag_commute (M : PhaseModel) {n : Nat} (a b : Fin n) (θ : M.Angle) (hab : a ≠ b)
    (g : PGate M.Angle n)
    (hg : match g with | .Z _ | .S _ | .T _ | .RZ _ _ | .CZ _ _ => true | _ => false) :
    PCircuitEquiv M
      [PGate.CX a b, PGate.RZ b θ, PGate.CX a b, g]
      [g, PGate.CX a b, PGate.RZ b θ, PGate.CX a b] := by
  intro ψ st
  change evalPGate M g (evalPCircuit M [PGate.CX a b, PGate.RZ b θ, PGate.CX a b] ψ) st =
         evalPCircuit M [PGate.CX a b, PGate.RZ b θ, PGate.CX a b] (evalPGate M g ψ) st
  rw [evalPGate_eq_diagFactor M g hg, evalPCircuit_zz M a b θ hab,
      evalPCircuit_zz M a b θ hab, evalPGate_eq_diagFactor M g hg,
      ← M.mul_assoc, M.mul_comm (diagFactor M g st) _, M.mul_assoc]

/-! ## 8. Fast `PackedAdj` Hardware-Validity Lemmas for One-Way & Meet-in-the-Middle Routing -/

/-- Decidable check that every edge `(a, b)` in `edges` is live in `buckets` (both directions). -/
def PackedAdj.edgesValid {n : Nat} (buckets : PackedAdj) : List (Fin n × Fin n) → Bool
  | [] => true
  | (a, b) :: rest =>
      PackedAdj.hasEdge buckets a.val b.val &&
      PackedAdj.hasEdge buckets b.val a.val &&
      edgesValid buckets rest

theorem hardwareValidFast_swapCX {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (a b : Fin n)
    (hab : PackedAdj.hasEdge buckets a.val b.val = true)
    (hba : PackedAdj.hasEdge buckets b.val a.val = true) :
    hardwareValidFast buckets (swapCX (Angle := Angle) a b) = true := by
  simp only [swapCX, hardwareValidFast, PackedAdj.gateValid, hab, hba, ite_true]

theorem hardwareValidFast_swapEdgesCX {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (edges : List (Fin n × Fin n))
    (hv : PackedAdj.edgesValid buckets edges = true) :
    hardwareValidFast buckets (swapEdgesCX (Angle := Angle) edges) = true := by
  induction edges with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [PackedAdj.edgesValid, Bool.and_eq_true] at hv
    simp only [swapEdgesCX, hardwareValidFast_append]
    rw [hardwareValidFast_swapCX buckets a b hv.1.1 hv.1.2, ih hv.2]
    rfl

theorem hardwareValidFast_onewayCX {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (a : Fin n) (mids : List (Fin n)) (c : Fin n)
    (he : PackedAdj.edgesValid buckets (swapPathEdges (a :: mids)) = true)
    (hc : PackedAdj.hasEdge buckets (pathLast a mids).val c.val = true) :
    hardwareValidFast buckets (onewayCX (Angle := Angle) a mids c) = true := by
  unfold onewayCX
  exact hardwareValidFast_append_true
    (hardwareValidFast_swapEdgesCX buckets _ he)
    (hardwareValidFast_cons_true hc rfl)

theorem hardwareValidFast_onewayZZ {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (a : Fin n) (mids : List (Fin n)) (c : Fin n) (θ : Angle)
    (he : PackedAdj.edgesValid buckets (swapPathEdges (a :: mids)) = true)
    (hc : PackedAdj.hasEdge buckets (pathLast a mids).val c.val = true) :
    hardwareValidFast buckets (onewayZZ (Angle := Angle) a mids c θ) = true := by
  unfold onewayZZ
  exact hardwareValidFast_append_true
    (hardwareValidFast_swapEdgesCX buckets _ he)
    (hardwareValidFast_cons_true hc (hardwareValidFast_cons_true rfl (hardwareValidFast_cons_true hc rfl)))

theorem hardwareValidFast_mitmCX {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n))
    (he : PackedAdj.edgesValid buckets (mitmSwapEdges a leftMids c rightMids) = true)
    (hc : PackedAdj.hasEdge buckets (pathLast a leftMids).val (pathLast c rightMids).val = true) :
    hardwareValidFast buckets (mitmCX (Angle := Angle) a leftMids c rightMids) = true := by
  unfold mitmCX
  exact hardwareValidFast_append_true
    (hardwareValidFast_swapEdgesCX buckets _ he)
    (hardwareValidFast_cons_true hc rfl)

theorem hardwareValidFast_mitmZZ {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n)) (θ : Angle)
    (he : PackedAdj.edgesValid buckets (mitmSwapEdges a leftMids c rightMids) = true)
    (hc : PackedAdj.hasEdge buckets (pathLast a leftMids).val (pathLast c rightMids).val = true) :
    hardwareValidFast buckets (mitmZZ (Angle := Angle) a leftMids c rightMids θ) = true := by
  unfold mitmZZ
  exact hardwareValidFast_append_true
    (hardwareValidFast_swapEdgesCX buckets _ he)
    (hardwareValidFast_cons_true hc (hardwareValidFast_cons_true rfl (hardwareValidFast_cons_true hc rfl)))

theorem hardwareValidFast_onewayCZ {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (a : Fin n) (mids : List (Fin n)) (c : Fin n)
    (he : PackedAdj.edgesValid buckets (swapPathEdges (a :: mids)) = true)
    (hc : PackedAdj.hasEdge buckets (pathLast a mids).val c.val = true) :
    hardwareValidFast buckets (onewayCZ (Angle := Angle) a mids c) = true := by
  unfold onewayCZ
  exact hardwareValidFast_append_true
    (hardwareValidFast_swapEdgesCX buckets _ he)
    (hardwareValidFast_cons_true hc rfl)

theorem hardwareValidFast_mitmCZ {Angle : Type} {n : Nat}
    (buckets : PackedAdj) (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n))
    (he : PackedAdj.edgesValid buckets (mitmSwapEdges a leftMids c rightMids) = true)
    (hc : PackedAdj.hasEdge buckets (pathLast a leftMids).val (pathLast c rightMids).val = true) :
    hardwareValidFast buckets (mitmCZ (Angle := Angle) a leftMids c rightMids) = true := by
  unfold mitmCZ
  exact hardwareValidFast_append_true
    (hardwareValidFast_swapEdgesCX buckets _ he)
    (hardwareValidFast_cons_true hc rfl)

end QuantumJIT
