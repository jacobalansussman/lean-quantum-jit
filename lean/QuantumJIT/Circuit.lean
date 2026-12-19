import QuantumJIT.Ring

/-!
  QuantumJIT.Circuit: Symbolic n-Qubit Clifford+T Circuit Semantics, Coupling-Map
  Validity, and Verified Equivalence Rewrites.

  `State n := (Fin n → Bool) → Amp` is defined for any `n : Nat`, and every rewrite lemma
  is proved once for all `n`.  Checking an instance of a lemma therefore costs the same
  at `n = 10` and at `n = 1000`: the kernel never enumerates amplitudes.  This is the
  ordinary behaviour of symbolic rewrite proofs (as in VOQC or Giallar).  It is NOT a
  claim that two arbitrary `n`-qubit circuits can be compared without exponential cost.

  `c₁ ≡ c₂` (`CircuitEquiv`) means equal action on every input state, with no
  global-phase slack.  `hardwareValid` checks only that the two endpoints of each
  CX / CZ / SWAP form a listed coupler, in either orientation; it does not check gate
  direction or native gate sets.
-/

namespace QuantumJIT

/-- Computational basis state of `n` qubits: maps each qubit `Fin n` to `Bool`. -/
abbrev Basis (n : Nat) := Fin n → Bool

/-- Exact quantum state vector over ℤ[ω, 1/2] for arbitrary `n` qubits. -/
abbrev State (n : Nat) := Basis n → Amp

/-- Pointwise semantic equivalence of two `n`-qubit quantum states. -/
def StateEq {n : Nat} (ψ φ : State n) : Prop :=
  ∀ b : Basis n, ψ b ≈ φ b

infix:50 " ≈ₛ " => StateEq

theorem StateEq.refl {n : Nat} (ψ : State n) : ψ ≈ₛ ψ := fun _ => Amp.equiv_refl _
theorem StateEq.symm {n : Nat} {ψ φ : State n} (h : ψ ≈ₛ φ) : φ ≈ₛ ψ := fun b => (h b).symm
theorem StateEq.trans {n : Nat} {ψ φ χ : State n} (h1 : ψ ≈ₛ φ) (h2 : φ ≈ₛ χ) : ψ ≈ₛ χ :=
  fun b => Amp.equiv_trans (h1 b) (h2 b)

/-- Update qubit `q` in basis state `b` to value `v`. -/
def setBit {n : Nat} (b : Basis n) (q : Fin n) (v : Bool) : Basis n :=
  fun i => if i = q then v else b i

/-- Flip qubit `q` in basis state `b`. -/
def flipBit {n : Nat} (b : Basis n) (q : Fin n) : Basis n :=
  setBit b q (!(b q))

/-- Swap qubits `p` and `q` in basis state `b`. -/
def swapBits {n : Nat} (b : Basis n) (p q : Fin n) : Basis n :=
  fun i => if i = p then b q else if i = q then b p else b i

@[simp] theorem setBit_same {n : Nat} (b : Basis n) (q : Fin n) (v : Bool) :
    setBit b q v q = v := by simp [setBit]

@[simp] theorem setBit_other {n : Nat} (b : Basis n) (q i : Fin n) (v : Bool) (h : i ≠ q) :
    setBit b q v i = b i := by simp [setBit, h]

@[simp] theorem flipBit_same {n : Nat} (b : Basis n) (q : Fin n) :
    flipBit b q q = !(b q) := by simp [flipBit, setBit]

@[simp] theorem flipBit_other {n : Nat} (b : Basis n) (q i : Fin n) (h : i ≠ q) :
    flipBit b q i = b i := by simp [flipBit, setBit, h]

theorem flipBit_flipBit {n : Nat} (b : Basis n) (q : Fin n) :
    flipBit (flipBit b q) q = b := by
  funext i
  by_cases h : i = q
  · subst h; simp [flipBit, setBit]
  · simp [flipBit, setBit, h]

theorem flipBit_comm {n : Nat} (b : Basis n) (p q : Fin n) (h : p ≠ q) :
    flipBit (flipBit b p) q = flipBit (flipBit b q) p := by
  funext i
  by_cases hp : i = p
  · subst hp; simp [flipBit, setBit, h]
  · by_cases hq : i = q
    · subst hq; simp [flipBit, setBit, Ne.symm h]
    · simp [flipBit, setBit, hp, hq]

theorem setBit_setBit_same {n : Nat} (b : Basis n) (q : Fin n) (v1 v2 : Bool) :
    setBit (setBit b q v1) q v2 = setBit b q v2 := by
  funext i
  by_cases h : i = q
  · subst h; simp [setBit]
  · simp [setBit, h]

theorem setBit_self {n : Nat} (b : Basis n) (q : Fin n) :
    setBit b q (b q) = b := by
  funext i
  by_cases h : i = q
  · subst h; simp [setBit]
  · simp [setBit, h]

theorem setBit_comm {n : Nat} (b : Basis n) (p q : Fin n) (vp vq : Bool) (h : p ≠ q) :
    setBit (setBit b p vp) q vq = setBit (setBit b q vq) p vp := by
  funext i
  by_cases hp : i = p
  · subst hp; simp [setBit, h]
  · by_cases hq : i = q
    · subst hq; simp [setBit, Ne.symm h]
    · simp [setBit, hp, hq]

/-- Universal Clifford+T + SWAP gate set on `n` qubits. -/
inductive Gate (n : Nat) where
  | X    (q : Fin n)
  | Z    (q : Fin n)
  | S    (q : Fin n)
  | T    (q : Fin n)
  | H    (q : Fin n)
  | CX   (c t : Fin n)
  | CZ   (a b : Fin n)
  | SWAP (a b : Fin n)
  deriving DecidableEq, Repr

/-- A quantum circuit is a list of gates applied left-to-right. -/
abbrev Circuit (n : Nat) := List (Gate n)

/-- Exact unitary action of a single gate on an `n`-qubit state vector. -/
def evalGate {n : Nat} (g : Gate n) (ψ : State n) : State n :=
  match g with
  | .X q => fun b => ψ (flipBit b q)
  | .Z q => fun b => if b q then Amp.mulZ ZOmega.negOne (ψ b) else ψ b
  | .S q => fun b => if b q then Amp.mulZ ZOmega.imgI (ψ b) else ψ b
  | .T q => fun b => if b q then Amp.mulZ ZOmega.omega (ψ b) else ψ b
  | .H q => fun b =>
      let u := ψ (setBit b q false)
      let v := ψ (setBit b q true)
      if b q then Amp.mulInvSqrt2 (Amp.sub u v)
             else Amp.mulInvSqrt2 (Amp.add u v)
  | .CX c t => fun b =>
      if c = t then ψ b
      else if b c then ψ (flipBit b t) else ψ b
  | .CZ a bq => fun b =>
      if a = bq then ψ b
      else if b a && b bq then Amp.mulZ ZOmega.negOne (ψ b) else ψ b
  | .SWAP a bq => fun b => ψ (swapBits b a bq)

/-- Exact unitary semantics of a circuit (left-to-right gate application). -/
def evalCircuit {n : Nat} : Circuit n → State n → State n
  | [], ψ => ψ
  | g :: gs, ψ => evalCircuit gs (evalGate g ψ)

theorem evalGate_congr {n : Nat} (g : Gate n) {ψ φ : State n} (h : ψ ≈ₛ φ) :
    evalGate g ψ ≈ₛ evalGate g φ := by
  intro b
  cases g with
  | X q => exact h (flipBit b q)
  | Z q =>
    simp only [evalGate]
    split
    · exact Amp.mulZ_congr _ (h b)
    · exact h b
  | S q =>
    simp only [evalGate]
    split
    · exact Amp.mulZ_congr _ (h b)
    · exact h b
  | T q =>
    simp only [evalGate]
    split
    · exact Amp.mulZ_congr _ (h b)
    · exact h b
  | H q =>
    simp only [evalGate]
    split
    · exact Amp.mulInvSqrt2_congr (Amp.sub_congr (h _) (h _))
    · exact Amp.mulInvSqrt2_congr (Amp.add_congr (h _) (h _))
  | CX c t =>
    simp only [evalGate]
    split
    · exact h b
    · split
      · exact h (flipBit b t)
      · exact h b
  | CZ a bq =>
    simp only [evalGate]
    split
    · exact h b
    · split
      · exact Amp.mulZ_congr _ (h b)
      · exact h b
  | SWAP a bq => exact h (swapBits b a bq)

theorem evalCircuit_congr {n : Nat} (c : Circuit n) {ψ φ : State n} (h : ψ ≈ₛ φ) :
    evalCircuit c ψ ≈ₛ evalCircuit c φ := by
  induction c generalizing ψ φ with
  | nil => exact h
  | cons g gs ih => exact ih (evalGate_congr g h)

theorem evalCircuit_append {n : Nat} (c1 c2 : Circuit n) (ψ : State n) :
    evalCircuit (c1 ++ c2) ψ = evalCircuit c2 (evalCircuit c1 ψ) := by
  induction c1 generalizing ψ with
  | nil => rfl
  | cons g gs ih => exact ih (evalGate g ψ)

/-- Exact unitary equivalence of two `n`-qubit circuits (for ALL input states `ψ`). -/
def CircuitEquiv {n : Nat} (c1 c2 : Circuit n) : Prop :=
  ∀ ψ : State n, evalCircuit c1 ψ ≈ₛ evalCircuit c2 ψ

infix:50 " ≡ " => CircuitEquiv

theorem CircuitEquiv.refl {n : Nat} (c : Circuit n) : c ≡ c :=
  fun _ => StateEq.refl _

theorem CircuitEquiv.symm {n : Nat} {c1 c2 : Circuit n} (h : c1 ≡ c2) : c2 ≡ c1 :=
  fun ψ => (h ψ).symm

theorem CircuitEquiv.trans {n : Nat} {c1 c2 c3 : Circuit n}
    (h1 : c1 ≡ c2) (h2 : c2 ≡ c3) : c1 ≡ c3 :=
  fun ψ => StateEq.trans (h1 ψ) (h2 ψ)

theorem CircuitEquiv.append {n : Nat} {a1 a2 b1 b2 : Circuit n}
    (ha : a1 ≡ a2) (hb : b1 ≡ b2) : (a1 ++ b1) ≡ (a2 ++ b2) := by
  intro ψ
  rw [evalCircuit_append, evalCircuit_append]
  exact StateEq.trans (evalCircuit_congr b1 (ha ψ)) (hb (evalCircuit a2 ψ))

/-- Rewrite a subcircuit in context: `pre ++ mid1 ++ post ≡ pre ++ mid2 ++ post`. -/
theorem CircuitEquiv.context {n : Nat} (pre post : Circuit n) {mid1 mid2 : Circuit n}
    (h : mid1 ≡ mid2) : (pre ++ mid1 ++ post) ≡ (pre ++ mid2 ++ post) :=
  CircuitEquiv.append (CircuitEquiv.append (CircuitEquiv.refl pre) h) (CircuitEquiv.refl post)

/-! ## Live Hardware Coupling-Map Validity Predicate -/

/-- Decidable check that a single gate uses only currently-live hardware couplers
    (undirected edges `(u, v)` or `(v, u)`). Single-qubit gates are always valid. -/
def gateHardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n)) : Gate n → Bool
  | .CX c t   => liveEdges.any (fun e => (e.1 == c && e.2 == t) || (e.1 == t && e.2 == c))
  | .CZ a b   => liveEdges.any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))
  | .SWAP a b => liveEdges.any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))
  | _         => true

/-- Decidable check that EVERY gate in a circuit obeys the live QPU coupling map
    (zero gates touch any dead or drifted coupler). -/
def hardwareValid {n : Nat} (liveEdges : List (Fin n × Fin n)) (c : Circuit n) : Bool :=
  c.all (gateHardwareValid liveEdges)

/-! ## First-Principles Verified Rewrite Library (Valid for ANY Qubit Count `n`) -/

theorem x_self_inverse {n : Nat} (q : Fin n) :
    [Gate.X q, Gate.X q] ≡ [] := by
  intro ψ b
  simp only [evalCircuit, evalGate, flipBit_flipBit]
  exact Amp.equiv_refl _

theorem z_self_inverse {n : Nat} (q : Fin n) :
    [Gate.Z q, Gate.Z q] ≡ [] := by
  intro ψ b
  simp only [evalCircuit, evalGate]
  cases hb : b q
  · simp [Amp.equiv_refl]
  · simp only [ite_true]
    exact Amp.equiv_trans (Amp.mulZ_mulZ _ _ _) (by rw [ZOmega.negOne_mul_negOne]; exact Amp.mulZ_one _)

theorem s_s_eq_z {n : Nat} (q : Fin n) :
    [Gate.S q, Gate.S q] ≡ [Gate.Z q] := by
  intro ψ b
  simp only [evalCircuit, evalGate]
  cases hb : b q
  · simp [Amp.equiv_refl]
  · simp only [ite_true]
    exact Amp.equiv_trans (Amp.mulZ_mulZ _ _ _) (by rw [ZOmega.imgI_mul_imgI]; exact Amp.equiv_refl _)

theorem t_t_eq_s {n : Nat} (q : Fin n) :
    [Gate.T q, Gate.T q] ≡ [Gate.S q] := by
  intro ψ b
  simp only [evalCircuit, evalGate]
  cases hb : b q
  · simp [Amp.equiv_refl]
  · simp only [ite_true]
    exact Amp.equiv_trans (Amp.mulZ_mulZ _ _ _) (by rw [ZOmega.omega_mul_omega]; exact Amp.equiv_refl _)

theorem h_self_inverse {n : Nat} (q : Fin n) :
    [Gate.H q, Gate.H q] ≡ [] := by
  intro ψ b
  simp only [evalCircuit, evalGate, setBit_same, setBit_setBit_same, Bool.false_eq_true, ite_false, ite_true]
  cases hb : b q
  · simp only [Bool.false_eq_true, ite_false]
    have hself : setBit b q false = b := by rw [← hb, setBit_self]
    rw [hself]
    exact Amp.hadamard_involution_plus (ψ b) (ψ (setBit b q true))
  · simp only [ite_true]
    have hself : setBit b q true = b := by rw [← hb, setBit_self]
    rw [hself]
    exact Amp.hadamard_involution_minus (ψ (setBit b q false)) (ψ b)

theorem cx_self_inverse {n : Nat} (c t : Fin n) :
    [Gate.CX c t, Gate.CX c t] ≡ [] := by
  intro ψ b
  simp only [evalCircuit, evalGate]
  by_cases hct : c = t
  · simp [hct, Amp.equiv_refl]
  · simp only [hct, ite_false]
    cases hbc : b c
    · simp [Amp.equiv_refl]
    · simp only [ite_true, flipBit_other b t c hct, hbc, flipBit_flipBit]
      exact Amp.equiv_refl _

/-- THE LIVE DEAD-COUPLER BRIDGE REWRITE (4 CNOTs instead of 3+1+3 = 7 for SWAP+CX+SWAP):
    When physical coupler `(a, c)` dies or drifts, route `CX a c` through a live neighbor `b`
    using ONLY live couplers `(a, b)` and `(b, c)` — preserving `b` even if `b` is entangled
    with the rest of a 127-qubit quantum state! -/
theorem cx_bridge_equiv {n : Nat} (a b c : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    [Gate.CX b c, Gate.CX a b, Gate.CX b c, Gate.CX a b] ≡ [Gate.CX a c] := by
  intro ψ st
  simp only [evalCircuit, evalGate, hab, hbc, hac, ite_false]
  cases ha : st a <;> cases hb : st b
  · -- a = 0, b = 0: all CNOTs are no-ops
    simp [ha, hb, Amp.equiv_refl]
  · -- a = 0, b = 1: CX b c fires twice and cancels!
    simp [ha, hb, flipBit_other st c b hbc, flipBit_other st c a hac, flipBit_flipBit, Amp.equiv_refl]
  · -- a = 1, b = 0: b flips to 1, CX b c flips c, b flips back to 0 => net flip on c!
    have h1 : flipBit st b a = true := by rw [flipBit_other st b a hab, ha]
    have h2 : flipBit st b b = true := by rw [flipBit_same, hb]; rfl
    have h3 : flipBit (flipBit st b) c a = true := by
      rw [flipBit_other _ c a hac, h1]
    have h4 : flipBit (flipBit st b) c b = true := by
      rw [flipBit_other _ c b hbc, h2]
    have h5 : flipBit (flipBit (flipBit st b) c) b = flipBit st c := by
      rw [flipBit_comm (flipBit st b) c b (Ne.symm hbc), flipBit_flipBit]
    simp [ha, hb, h1, h2, h3, h4, h5, Amp.equiv_refl]
  · -- a = 1, b = 1: b flips to 0, second CX b c skipped, first CX b c fires => net flip on c!
    have h1 : flipBit st b a = true := by rw [flipBit_other st b a hab, ha]
    have h2 : flipBit st b b = false := by rw [flipBit_same, hb]; rfl
    have h3 : flipBit (flipBit st b) b b = true := by rw [flipBit_flipBit, hb]
    have h4 : flipBit (flipBit st b) b = st := flipBit_flipBit st b
    simp [ha, hb, h1, h2, h3, h4, Amp.equiv_refl]

/-- 3-CNOT SWAP decomposition: `[CX a b, CX b a, CX a b] ≡ [SWAP a b]`. -/
theorem cx_swap_decomp {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    [Gate.CX a b, Gate.CX b a, Gate.CX a b] ≡ [Gate.SWAP a b] := by
  intro ψ st
  have hba : b ≠ a := Ne.symm hab
  simp only [evalCircuit, evalGate, hab, hba, ite_false]
  cases ha : st a <;> cases hb : st b
  · simp only [ha, hb, Bool.false_eq_true, ite_false]
    have hst : swapBits st a b = st := by
      funext i
      by_cases hi1 : i = a
      · subst hi1; simp [swapBits, ha, hb]
      · by_cases hi2 : i = b
        · subst hi2; simp [swapBits, ha, hb, hi1]
        · simp [swapBits, hi1, hi2]
    rw [hst]; exact Amp.equiv_refl _
  · have h1 : flipBit st a a = true := by rw [flipBit_same, ha]; rfl
    simp only [ha, hb, h1, Bool.false_eq_true, ite_false, ite_true]
    have hst : flipBit (flipBit st a) b = swapBits st a b := by
      funext i
      by_cases hi1 : i = a
      · subst hi1; simp [swapBits, flipBit, setBit, ha, hb, hab]
      · by_cases hi2 : i = b
        · subst hi2; simp [swapBits, flipBit, setBit, ha, hb, hi1]
        · simp [swapBits, flipBit, setBit, hi1, hi2]
    rw [hst]; exact Amp.equiv_refl _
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
    rw [hst]; exact Amp.equiv_refl _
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
    rw [hst]; exact Amp.equiv_refl _

/-- CNOTs sharing the same control commute (enables global gate cancellation!). -/
theorem cx_commute_same_ctrl {n : Nat} (c t1 t2 : Fin n)
    (h1 : c ≠ t1) (h2 : c ≠ t2) (ht : t1 ≠ t2) :
    [Gate.CX c t1, Gate.CX c t2] ≡ [Gate.CX c t2, Gate.CX c t1] := by
  intro ψ st
  simp only [evalCircuit, evalGate, h1, h2, ite_false]
  cases hc : st c
  · simp [Amp.equiv_refl]
  · simp only [ite_true, flipBit_other st t2 c h2, flipBit_other st t1 c h1, hc]
    rw [flipBit_comm st t2 t1 (Ne.symm ht)]
    exact Amp.equiv_refl _

/-- CNOTs sharing the same target commute. -/
theorem cx_commute_same_tgt {n : Nat} (c1 c2 t : Fin n)
    (h1 : c1 ≠ t) (h2 : c2 ≠ t) :
    [Gate.CX c1 t, Gate.CX c2 t] ≡ [Gate.CX c2 t, Gate.CX c1 t] := by
  intro ψ st
  simp only [evalCircuit, evalGate, h1, h2, ite_false]
  cases hbc1 : st c1 <;> cases hbc2 : st c2
  · simp [hbc1, hbc2, Amp.equiv_refl]
  · simp [hbc1, hbc2, flipBit_other st t c1 h1, Amp.equiv_refl]
  · simp [hbc1, hbc2, flipBit_other st t c2 h2, Amp.equiv_refl]
  · simp [hbc1, hbc2, flipBit_other st t c1 h1, flipBit_other st t c2 h2, flipBit_flipBit, Amp.equiv_refl]

/-- CNOT conjugated by Hadamards on target equals native CZ (`[H t, CX c t, H t] ≡ [CZ c t]`). -/
theorem cx_h_conjugate_cz {n : Nat} (c t : Fin n) (hct : c ≠ t) :
    [Gate.H t, Gate.CX c t, Gate.H t] ≡ [Gate.CZ c t] := by
  intro ψ st
  simp only [evalCircuit, evalGate, hct, ite_false]
  have hcf : setBit st t false c = st c := setBit_other st t c false hct
  have hct' : setBit st t true c = st c := setBit_other st t c true hct
  have hff : flipBit (setBit st t false) t = setBit st t true := by
    funext i; by_cases hi : i = t
    · subst hi; simp [flipBit, setBit]
    · simp [flipBit, setBit, hi]
  have hft : flipBit (setBit st t true) t = setBit st t false := by
    funext i; by_cases hi : i = t
    · subst hi; simp [flipBit, setBit]
    · simp [flipBit, setBit, hi]
  cases hc : st c
  · -- Control is 0: CX is no-op, H*H cancels to identity!
    simp only [hcf, hct', hc, Bool.false_eq_true, Bool.false_and, ite_false,
               setBit_same, setBit_setBit_same]
    cases ht : st t
    · simp only [Bool.false_eq_true, ite_false]
      have hs : setBit st t false = st := by rw [← ht, setBit_self]
      rw [hs]
      exact Amp.hadamard_involution_plus (ψ st) (ψ (setBit st t true))
    · simp only [ite_true]
      have hs : setBit st t true = st := by rw [← ht, setBit_self]
      rw [hs]
      exact Amp.hadamard_involution_minus (ψ (setBit st t false)) (ψ st)
  · -- Control is 1: CX swaps (t=0) and (t=1) between Hadamards => Z on t!
    simp only [hcf, hct', hc, ite_true, Bool.true_and, hff, hft,
               setBit_same, setBit_setBit_same, Bool.false_eq_true, ite_false]
    let u := ψ (setBit st t false)
    let v := ψ (setBit st t true)
    cases ht : st t
    · -- t = 0: (1/√2)((1/√2)(u - v) + (1/√2)(u + v)) ≈ u
      simp only [Bool.false_eq_true, ite_false]
      have hs : setBit st t false = st := by rw [← ht, setBit_self]
      have hcomm : Amp.mulInvSqrt2 (Amp.add (Amp.mulInvSqrt2 (Amp.sub u v)) (Amp.mulInvSqrt2 (Amp.add u v))) ≈
                   Amp.mulInvSqrt2 (Amp.add (Amp.mulInvSqrt2 (Amp.add u v)) (Amp.mulInvSqrt2 (Amp.sub u v))) :=
        Amp.mulInvSqrt2_congr (Amp.add_comm _ _)
      have hres := Amp.equiv_trans hcomm (Amp.hadamard_involution_plus u v)
      simpa only [u, v, hs] using hres
    · -- t = 1: (1/√2)((1/√2)(u - v) - (1/√2)(u + v)) ≈ -v
      simp only [ite_true]
      have hs : setBit st t true = st := by rw [← ht, setBit_self]
      have hsw : Amp.sub (Amp.mulInvSqrt2 (Amp.sub u v)) (Amp.mulInvSqrt2 (Amp.add u v)) ≈
                 Amp.mulZ ZOmega.negOne (Amp.sub (Amp.mulInvSqrt2 (Amp.add u v)) (Amp.mulInvSqrt2 (Amp.sub u v))) :=
        Amp.sub_swap_neg _ _
      have hmul : Amp.mulInvSqrt2 (Amp.mulZ ZOmega.negOne (Amp.sub (Amp.mulInvSqrt2 (Amp.add u v)) (Amp.mulInvSqrt2 (Amp.sub u v)))) ≈
                  Amp.mulZ ZOmega.negOne (Amp.mulInvSqrt2 (Amp.sub (Amp.mulInvSqrt2 (Amp.add u v)) (Amp.mulInvSqrt2 (Amp.sub u v)))) := by
        unfold Amp.equiv Amp.mulInvSqrt2 Amp.mulZ
        dsimp only
        rw [← ZOmega.mul_assoc, ZOmega.mul_comm ZOmega.sqrt2 ZOmega.negOne, ZOmega.mul_assoc]
      have hstep := Amp.equiv_trans (Amp.mulInvSqrt2_congr hsw)
                      (Amp.equiv_trans hmul (Amp.mulZ_congr ZOmega.negOne (Amp.hadamard_involution_minus u v)))
      simpa only [u, v, hs] using hstep

/-- CZ is symmetric (`[CZ a b] ≡ [CZ b a]`). -/
theorem cz_symm {n : Nat} (a b : Fin n) : [Gate.CZ a b] ≡ [Gate.CZ b a] := by
  intro ψ st
  simp only [evalCircuit, evalGate]
  by_cases hab : a = b
  · subst hab; simp [Amp.equiv_refl]
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ite_false, Bool.and_comm (st a) (st b)]
    exact Amp.equiv_refl _

/-! ## General k-Hop Linear Parity-Ladder Bridge (`4(k-1)` CNOTs for ANY path length `k`) -/

/-- Decidable check that qubit `x` does not appear in list `qs`. -/
def notIn {n : Nat} (x : Fin n) : List (Fin n) → Bool
  | [] => true
  | q :: qs => (x != q) && notIn x qs

/-- Decidable check that all qubits in `qs` are pairwise distinct. -/
def allDistinct {n : Nat} : List (Fin n) → Bool
  | [] => true
  | q :: qs => notIn q qs && allDistinct qs

private theorem notIn_cons_true {n : Nat} {x q : Fin n} {qs : List (Fin n)}
    (h : notIn x (q :: qs) = true) : x ≠ q ∧ notIn x qs = true := by
  simp only [notIn, Bool.and_eq_true, bne_iff_ne] at h
  exact h

private theorem allDistinct_cons_true {n : Nat} {q : Fin n} {qs : List (Fin n)}
    (h : allDistinct (q :: qs) = true) : notIn q qs = true ∧ allDistinct qs = true := by
  simp only [allDistinct, Bool.and_eq_true] at h
  exact h

/-- Flip every qubit in `qs` in basis state `b`. -/
def flipAll {n : Nat} : List (Fin n) → Basis n → Basis n
  | [], b => b
  | q :: qs, b => flipBit (flipAll qs b) q

theorem flipAll_other {n : Nat} (qs : List (Fin n)) (b : Basis n) (x : Fin n)
    (hx : notIn x qs = true) : flipAll qs b x = b x := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rcases notIn_cons_true hx with ⟨hne, hrest⟩
    simp only [flipAll, flipBit_other _ q x hne, ih hrest]

theorem flipBit_flipAll_comm {n : Nat} (qs : List (Fin n)) (b : Basis n) (x : Fin n)
    (hx : notIn x qs = true) : flipBit (flipAll qs b) x = flipAll qs (flipBit b x) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rcases notIn_cons_true hx with ⟨hne, hrest⟩
    simp only [flipAll]
    rw [flipBit_comm _ q x (Ne.symm hne), ih hrest]

theorem flipAll_flipAll {n : Nat} (qs : List (Fin n)) (b : Basis n)
    (hnd : allDistinct qs = true) : flipAll qs (flipAll qs b) = b := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rcases allDistinct_cons_true hnd with ⟨hnot, hrest⟩
    simp only [flipAll]
    rw [← flipBit_flipAll_comm qs (flipAll qs b) q hnot, flipBit_flipBit, ih hrest]

/-- V-ladder subcircuit `vLadderRev a revMids c`:
    When `a = 1`, flips every qubit in `c :: revMids`; when `a = 0`, acts as identity.
    Uses `2 * revMids.length + 1` CNOTs strictly along adjacent edges of `[a] ++ revMids.reverse ++ [c]`. -/
def vLadderRev {n : Nat} (a : Fin n) : List (Fin n) → Fin n → Circuit n
  | [], c => [Gate.CX a c]
  | b :: rest, c => [Gate.CX b c] ++ vLadderRev a rest b ++ [Gate.CX b c]

theorem evalCircuit_vLadderRev {n : Nat} (a : Fin n) (revMids : List (Fin n)) (c : Fin n)
    (hnd : allDistinct (a :: c :: revMids) = true) (ψ : State n) (st : Basis n) :
    evalCircuit (vLadderRev a revMids c) ψ st ≈
      (if st a then ψ (flipAll (c :: revMids) st) else ψ st) := by
  induction revMids generalizing c ψ st with
  | nil =>
    rcases allDistinct_cons_true hnd with ⟨ha_not, _⟩
    rcases notIn_cons_true ha_not with ⟨hac, _⟩
    simp only [vLadderRev, evalCircuit, evalGate, hac, ite_false, flipAll]
    cases st a <;> simp [Amp.equiv_refl]
  | cons b rest ih =>
    rcases allDistinct_cons_true hnd with ⟨ha_not, hc_dist⟩
    rcases notIn_cons_true ha_not with ⟨hac, ha_not_br⟩
    rcases notIn_cons_true ha_not_br with ⟨hab, ha_not_r⟩
    rcases allDistinct_cons_true hc_dist with ⟨hc_not_br, hb_dist⟩
    rcases notIn_cons_true hc_not_br with ⟨hcb, hc_not_r⟩
    rcases allDistinct_cons_true hb_dist with ⟨hb_not_r, hr_dist⟩
    have hbc : b ≠ c := Ne.symm hcb
    have hnd_ih : allDistinct (a :: b :: rest) = true := by
      simp only [allDistinct, notIn, Bool.and_eq_true, bne_iff_ne]
      exact ⟨⟨hab, ha_not_r⟩, ⟨hb_not_r, hr_dist⟩⟩
    simp only [vLadderRev]
    rw [evalCircuit_append, evalCircuit_append]
    simp only [evalCircuit, evalGate, hbc, ite_false]
    let φ : State n := fun x => if x b = true then ψ (flipBit x c) else ψ x
    cases hsb : st b <;> cases hsa : st a
    · -- b = false, a = false
      simp only [hsb, Bool.false_eq_true, ite_false]
      have h1 := ih b hnd_ih φ st
      simp only [hsa, Bool.false_eq_true, ite_false] at h1
      simpa only [φ, hsb, Bool.false_eq_true, ite_false] using h1
    · -- b = false, a = true
      simp only [hsb, hsa, Bool.false_eq_true, ite_false, ite_true]
      have h1 := ih b hnd_ih φ st
      simp only [hsa, ite_true] at h1
      have hfb : flipAll (b :: rest) st b = true := by
        simp only [flipAll, flipBit_same, flipAll_other rest st b hb_not_r, hsb]
        rfl
      dsimp only [φ] at h1
      rw [hfb] at h1
      simpa only [ite_true, flipAll] using h1
    · -- b = true, a = false
      simp only [hsb, hsa, Bool.false_eq_true, ite_false, ite_true]
      have h1 := ih b hnd_ih φ (flipBit st c)
      have hfa : flipBit st c a = false := by rw [flipBit_other st c a hac, hsa]
      simp only [hfa, Bool.false_eq_true, ite_false] at h1
      have hfb : flipBit st c b = true := by rw [flipBit_other st c b hbc, hsb]
      simpa only [φ, hfb, ite_true, flipBit_flipBit] using h1
    · -- b = true, a = true
      simp only [hsb, hsa, ite_true]
      have h1 := ih b hnd_ih φ (flipBit st c)
      have hfa : flipBit st c a = true := by rw [flipBit_other st c a hac, hsa]
      simp only [hfa, ite_true] at h1
      have hfb : flipAll (b :: rest) (flipBit st c) b = false := by
        simp only [flipAll, flipBit_same, flipAll_other rest _ b hb_not_r,
                   flipBit_other st c b hbc, hsb]
        rfl
      have hcomm : flipAll (b :: rest) (flipBit st c) = flipAll (c :: b :: rest) st := by
        change flipAll (b :: rest) (flipBit st c) = flipBit (flipAll (b :: rest) st) c
        rw [← flipBit_flipAll_comm (b :: rest) st c hc_not_br]
      dsimp only [φ] at h1
      rw [hfb] at h1
      simp only [Bool.false_eq_true, ite_false] at h1
      rw [hcomm] at h1
      exact h1

/-- Linear `4 * mids.length`-CNOT bridge for `CX a c` along any simple path
    `a -> mids[0] -> ... -> mids[k-1] -> c` (beats naive `6k + 1` SWAP routing for all `k ≥ 1`). -/
def linearBridge {n : Nat} (a : Fin n) (mids : List (Fin n)) (c : Fin n) : Circuit n :=
  match mids.reverse with
  | [] => [Gate.CX a c]
  | b :: rest => vLadderRev a (b :: rest) c ++ vLadderRev a rest b

/-- Exact n-qubit equivalence proof for `linearBridge` of ANY hop count `k`! -/
theorem linear_bridge_equiv {n : Nat} (a : Fin n) (mids : List (Fin n)) (c : Fin n)
    (hnd : allDistinct (a :: c :: mids.reverse) = true) :
    linearBridge a mids c ≡ [Gate.CX a c] := by
  unfold linearBridge
  cases hrev : mids.reverse with
  | nil => exact CircuitEquiv.refl [Gate.CX a c]
  | cons b rest =>
    rw [hrev] at hnd
    rcases allDistinct_cons_true hnd with ⟨ha_not, hc_dist⟩
    rcases notIn_cons_true ha_not with ⟨hac, ha_not_br⟩
    rcases notIn_cons_true ha_not_br with ⟨hab, ha_not_r⟩
    rcases allDistinct_cons_true hc_dist with ⟨hc_not_br, hb_dist⟩
    rcases allDistinct_cons_true hb_dist with ⟨hb_not_r, hr_dist⟩
    have hnd_ih : allDistinct (a :: b :: rest) = true := by
      simp only [allDistinct, notIn, Bool.and_eq_true, bne_iff_ne]
      exact ⟨⟨hab, ha_not_r⟩, ⟨hb_not_r, hr_dist⟩⟩
    intro ψ st
    rw [evalCircuit_append]
    simp only [evalCircuit, evalGate, hac, ite_false]
    have houter := evalCircuit_vLadderRev a rest b hnd_ih
                     (evalCircuit (vLadderRev a (b :: rest) c) ψ) st
    cases hsa : st a
    · simp only [hsa, Bool.false_eq_true, ite_false] at houter ⊢
      have hinner := evalCircuit_vLadderRev a (b :: rest) c hnd ψ st
      simp only [hsa, Bool.false_eq_true, ite_false] at hinner
      exact Amp.equiv_trans houter hinner
    · simp only [hsa, ite_true] at houter ⊢
      have hst1_a : flipAll (b :: rest) st a = true := by
        rw [flipAll_other (b :: rest) st a ha_not_br, hsa]
      have hinner := evalCircuit_vLadderRev a (b :: rest) c hnd ψ (flipAll (b :: rest) st)
      simp only [hst1_a, ite_true] at hinner
      have hcancel : flipAll (c :: b :: rest) (flipAll (b :: rest) st) = flipBit st c := by
        change flipBit (flipAll (b :: rest) (flipAll (b :: rest) st)) c = flipBit st c
        rw [flipAll_flipAll (b :: rest) st hb_dist]
      rw [hcancel] at hinner
      exact Amp.equiv_trans houter hinner

end QuantumJIT
