import QuantumJIT.Pauli

/-!
  QuantumJIT.QEC: Single-Ancilla Syndrome-Extraction Schedules — Pauli Propagation of
  Single Ancilla Faults ("Hook Errors") for a Dead-Qubit Surface-Code Super-Stabilizer
  and for Individual Weight-6 Checks of the Gross `[[144, 12, 12]]` Code.

  Pure core Lean 4.20.0 (no Mathlib, no `sorry`, no `native_decide`).

  WHAT IS AND IS NOT PROVED (read this before citing any theorem below)
  * Everything is in the phase-free Pauli picture of `QuantumJIT.Pauli`.
  * Each theorem concerns ONE stabilizer measured by ONE ancilla through a serial list of
    CNOTs.  Faults are single-qubit X/Y/Z on that ancilla, between gates.  There are no
    data-qubit faults, no two-qubit-gate faults, no measurement errors, no interaction
    between the schedules of different checks, and no multi-round circuit.
  * No code is formalised: no parity-check matrices, no stabilizer group, no logical
    operators derived from a code, and neither `k` nor `d` of any code is proved.  The
    supports of individual checks are written out by hand (they agree with the published
    Gross-code polynomials; that agreement is checked in Python, not in Lean).
  * `hookErrorFree` is relative to a user-supplied list of qubits `logicalAxis`.  In the
    surface-code namespace that list is the support of a minimum-weight logical operator.
    In the Gross namespace `yCycleAxis` is a column of six L-block qubits and is NOT a
    logical operator of the code, so `gross_code_144_hook_verified` only says the residual
    hook error meets that particular column in fewer than two qubits.
  * `maxResidualWeight` is the axis-free measure.  Surface-code super-stabilizer: accepted
    schedules 1, rejected schedules 2 (`super_schedules_max_residual_weight`).  Gross
    X-check: 3 for BOTH CNOT orders (`gross_x_check_max_residual_weight`).
  * None of this is a circuit-level distance statement.  Effective distances quoted in the
    paper come from Stim (`shortest_graphlike_error`) on full memory circuits.

  Definitions & theorems:
  1. `propagateFault`: pushes a single-qubit Pauli injected at gate position `pos`
     through the rest of a schedule.
  2. `measuresStabilizer anc target sched`: the schedule is Clifford, `target` is trivial
     on `anc`, back-propagating `Z_anc` gives `target · Z_anc`, and `X_anc` is fixed.
     (Signs are not tracked, so a schedule measuring `−target` also passes.)
     `measuresStabilizer_nondestructive`: under that predicate, an operator off the
     ancilla that commutes with `target` is mapped to one commuting with `Z_anc`.
  3. `hookErrorFree`, `preservesLogicalDistance`, `maxResidualWeight`: decidable
     single-ancilla-fault predicates, see above.
  4. Namespace `SurfaceCodeD5` (26 qubits; one dead data qubit, weight-6 super-stabilizers):
     `badSuperSchedule` and `badSuperScheduleNearest` satisfy `measuresStabilizer` yet
     fail the hook predicates; `goodSuperSchedule` / `goodSuperScheduleX` pass.
  5. Namespace `GrossCode144` (144 data + 2 ancilla qubits; ONE X check `grossX0` and ONE
     Z check `grossZ_3_3`): commutation, `measuresStabilizer` for `badGrossXSchedule`,
     `goodGrossXSchedule`, `goodGrossZSchedule`, and the axis-relative hook comparison.
-/

namespace QuantumJIT

/-! ## Single-Qubit Fault Injection & Pauli Propagation -/

/-- Single-qubit Pauli fault channel (`X`, `Y`, or `Z`). -/
inductive SinglePauli where
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- Exhaustive list of non-trivial single-qubit Pauli faults. -/
def allSinglePaulis : List SinglePauli := [.X, .Y, .Z]

/-- Embed a single-qubit fault on qubit `q` into `Pauli n`. -/
def singleFault {n : Nat} (q : Fin n) : SinglePauli → Pauli n
  | .X => Pauli.singleX q
  | .Y => Pauli.singleY q
  | .Z => Pauli.singleZ q

/-- Propagate a single-qubit fault `(q, pt)` inserted right AFTER the first `pos` gates
    of `sched` forward through the remaining gates `sched.drop pos`. -/
def propagateFault {n : Nat} (sched : Circuit n) (pos : Nat)
    (q : Fin n) (pt : SinglePauli) : Pauli n :=
  conjCircuit (sched.drop pos) (singleFault q pt)

/-! ## Exact Stabilizer Measurement & Non-Destructiveness -/

/-- Exact decidable predicate that Clifford schedule `sched` measures `target` on ancilla `anc`
    (prepared in `|0⟩` and read out in the `Z` basis) with zero ancilla entanglement left behind:
    1. All gates in `sched` are Clifford.
    2. `target` acts trivially on `anc` (pure data-qubit operator).
    3. Backward propagation `U† Z_anc U = target · Z_anc` (readout extracts `target`).
    4. Backward propagation `U† X_anc U = X_anc` (no back-action onto commuting data operators). -/
def measuresStabilizer {n : Nat} (anc : Fin n) (target : Pauli n) (sched : Circuit n) : Bool :=
  isCliffordCircuit sched &&
  !(target.isNonTrivialAt anc) &&
  (conjCircuitBack sched (Pauli.singleZ anc) == Pauli.mul target (Pauli.singleZ anc)) &&
  (conjCircuitBack sched (Pauli.singleX anc) == Pauli.singleX anc)

private theorem sympInner_singleZ_eq_xMask {n : Nat} (p : Pauli n) (anc : Fin n) :
    Pauli.sympInner p (Pauli.singleZ anc) = p.xMask anc := by
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      Pauli.sympInnerAux p (Pauli.singleZ anc) k hk =
        if anc.val < k then p.xMask anc else false := by
    intro k hk
    induction k with
    | zero => simp [Pauli.sympInnerAux]
    | succ k ih =>
      simp only [Pauli.sympInnerAux]
      rw [ih (Nat.le_of_lt hk)]
      simp only [Pauli.sympBit, Pauli.singleZ]
      by_cases heq : (⟨k, hk⟩ : Fin n) = anc
      · have hval : anc.val = k := by rw [← heq]
        have hlt1 : anc.val < k + 1 := by omega
        have hlt0 : ¬(anc.val < k) := by omega
        simp only [heq, beq_self_eq_true, Bool.and_true, Bool.and_false, hlt1, hlt0,
                   ite_true, ite_false]
        cases p.xMask anc <;> rfl
      · have hne : (⟨k, hk⟩ == anc) = false := beq_false_of_ne heq
        have hval : anc.val ≠ k := fun h => heq (Fin.ext h.symm)
        have hiff : (anc.val < k + 1) ↔ (anc.val < k) := by omega
        simp only [hne, Bool.and_false, hiff]
        cases (if anc.val < k then p.xMask anc else false) <;> rfl
  unfold Pauli.sympInner
  rw [haux n (Nat.le_refl n)]
  simp [anc.isLt]

private theorem sympInner_mul_right {n : Nat} (p q r : Pauli n) :
    Pauli.sympInner p (Pauli.mul q r) =
      xor (Pauli.sympInner p q) (Pauli.sympInner p r) := by
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      Pauli.sympInnerAux p (Pauli.mul q r) k hk =
        xor (Pauli.sympInnerAux p q k hk) (Pauli.sympInnerAux p r k hk) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Pauli.sympInnerAux]
      rw [ih (Nat.le_of_lt hk)]
      simp only [Pauli.sympBit, Pauli.mul]
      cases p.xMask ⟨k, hk⟩ <;> cases p.zMask ⟨k, hk⟩ <;>
        cases q.xMask ⟨k, hk⟩ <;> cases q.zMask ⟨k, hk⟩ <;>
        cases r.xMask ⟨k, hk⟩ <;> cases r.zMask ⟨k, hk⟩ <;>
        cases Pauli.sympInnerAux p q k (Nat.le_of_lt hk) <;>
        cases Pauli.sympInnerAux p r k (Nat.le_of_lt hk) <;> rfl
  exact haux n (Nat.le_refl n)

/-- Symbolic soundness theorem (valid for arbitrary `n : Nat`):
    Whenever `measuresStabilizer anc target sched = true`, ANY data-qubit observable `op`
    (acting trivially on `anc`) that commutes with `target` is mapped by `sched` to an
    operator commuting with the readout `Z_anc`.  (Phase-free statement: it does not track
    signs, and it says nothing about what the schedule does to the data qubits beyond this
    commutation property.) -/
theorem measuresStabilizer_nondestructive {n : Nat} (anc : Fin n) (target op : Pauli n)
    (sched : Circuit n)
    (hmeas : measuresStabilizer anc target sched = true)
    (hdata : op.xMask anc = false)
    (hcomm : Pauli.commutes op target = true) :
    Pauli.commutes (conjCircuit sched op) (Pauli.singleZ anc) = true := by
  unfold measuresStabilizer at hmeas
  simp only [Bool.and_eq_true] at hmeas
  have hbackZ : conjCircuitBack sched (Pauli.singleZ anc) = Pauli.mul target (Pauli.singleZ anc) :=
    (Pauli.eqBool_eq_true_iff _ _).mp hmeas.1.2
  have hstep :
      Pauli.commutes (conjCircuit sched op) (Pauli.singleZ anc) =
        Pauli.commutes op (conjCircuitBack sched (Pauli.singleZ anc)) := by
    have h1 := conjCircuit_preserves_commutation sched op (conjCircuitBack sched (Pauli.singleZ anc))
    rw [conjCircuit_back_cancel] at h1
    exact h1
  rw [hstep, hbackZ]
  unfold Pauli.commutes at hcomm ⊢
  rw [sympInner_mul_right, sympInner_singleZ_eq_xMask, hdata]
  cases h : Pauli.sympInner op target
  · rfl
  · simp [h] at hcomm

/-! ## Formal Hook-Error Freedom & Distance-Preservation Predicates -/

/-- Minimum total Pauli weight of `err` over its coset `{err · g | g ∈ localGroup}`
    (modulo local stabilizer and gauge generators). -/
def minCosetWeight {n : Nat} (localGroup : List (Pauli n)) (err : Pauli n) : Nat :=
  localGroup.foldl (fun best g => Nat.min best (Pauli.mul err g).weight) err.weight

/-- A single data error `dataErr` is hook-safe along `logicalAxis` modulo `localGroup`
    if every minimum-weight coset representative has weight ≤ 1 restricted to `logicalAxis`. -/
def faultHookSafe {n : Nat} (logicalAxis : List (Fin n))
    (localGroup : List (Pauli n)) (dataErr : Pauli n) : Bool :=
  let weighted := localGroup.map fun g =>
    let rep := Pauli.mul dataErr g
    (rep, rep.weight)
  let wMin := weighted.foldl (fun best rw => Nat.min best rw.2) dataErr.weight
  weighted.all fun rw =>
    if rw.2 == wMin then
      decide (rw.1.weightOn logicalAxis ≤ 1)
    else
      true

/-- Decidable hook-error freedom predicate: checks ALL fault injection sites
    `pos ∈ {0, ..., sched.length}`, ALL ancilla qubits in `ancs`, and ALL single-qubit
    Pauli faults `{X, Y, Z}` to guarantee no single ancilla fault produces a data error
    (modulo `localGroup`) with weight ≥ 2 along `logicalAxis`. -/
def hookErrorFree {n : Nat} (logicalAxis : List (Fin n))
    (ancs : List (Fin n)) (localGroup : List (Pauli n)) (sched : Circuit n) : Bool :=
  (List.range (sched.length + 1)).all fun pos =>
    ancs.all fun anc =>
      allSinglePaulis.all fun pt =>
        let dataErr := (propagateFault sched pos anc pt).clearQubits ancs
        faultHookSafe logicalAxis localGroup dataErr

/-- Single-fault weight-reduction predicate for ONE given operator `logicalOp` (this is not a
    code-distance statement: it quantifies over one hand-supplied operator and one ancilla
    fault, not over all logical representatives or multi-fault paths).  No single ancilla fault at any gate site
    combined with any `g ∈ localGroup` can shrink the remaining weight of `logicalOp` by ≥ 2
    (i.e. `1 + weight(logicalOp · dataErr · g) ≥ weight(logicalOp)` always holds). -/
def preservesLogicalDistance {n : Nat} (logicalOp : Pauli n)
    (ancs : List (Fin n)) (localGroup : List (Pauli n)) (sched : Circuit n) : Bool :=
  (List.range (sched.length + 1)).all fun pos =>
    ancs.all fun anc =>
      allSinglePaulis.all fun pt =>
        let dataErr := (propagateFault sched pos anc pt).clearQubits ancs
        localGroup.all fun g =>
          decide (logicalOp.weight ≤ (Pauli.mul logicalOp (Pauli.mul dataErr g)).weight + 1)

/-- Axis-free hook measure: the largest data-error weight, minimised over `localGroup`, that
    any single-qubit Pauli fault on an ancilla in `ancs` at any position of `sched` can leave
    behind.  Unlike `hookErrorFree`, no "logical axis" is supplied by the user, so the value
    does not depend on a hand-chosen qubit list.  It is still a property of ONE extraction
    schedule in isolation (ancilla faults only), not a circuit-level distance. -/
def maxResidualWeight {n : Nat} (ancs : List (Fin n)) (localGroup : List (Pauli n))
    (sched : Circuit n) : Nat :=
  (List.range (sched.length + 1)).foldl (fun acc pos =>
    ancs.foldl (fun acc anc =>
      allSinglePaulis.foldl (fun acc pt =>
        Nat.max acc (minCosetWeight localGroup
          ((propagateFault sched pos anc pt).clearQubits ancs))) acc) acc) 0

/-! ## Active-Support Fast Predicates & Soundness Lifting (Scales to 144–1,000+ Qubits) -/

/-- Support-restricted stabilizer measurement check (`O(|supp|)` instead of `O(n)`). -/
def measuresStabilizerOn {n : Nat} (supp : List (Fin n)) (anc : Fin n)
    (target : Pauli n) (sched : Circuit n) : Bool :=
  isCliffordCircuit sched &&
  !(target.isNonTrivialAt anc) &&
  Pauli.eqOn supp (conjCircuitBack sched (Pauli.singleZ anc)) (Pauli.mul target (Pauli.singleZ anc)) &&
  Pauli.eqOn supp (conjCircuitBack sched (Pauli.singleX anc)) (Pauli.singleX anc)

/-- Soundness lifting theorem (valid for arbitrary `n : Nat`):
    If `anc ∈ supp`, `target` acts trivially outside `supp`, and every gate of `sched`
    lies inside `supp`, then `measuresStabilizerOn` implies full `n`-qubit `measuresStabilizer`! -/
theorem measuresStabilizerOn_sound {n : Nat} (supp : List (Fin n)) (anc : Fin n)
    (target : Pauli n) (sched : Circuit n)
    (hanc : Pauli.memFin anc supp = true)
    (htarg : ∀ i : Fin n, Pauli.memFin i supp = false → target.xMask i = false ∧ target.zMask i = false)
    (hsched : circuitInSupport supp sched = true)
    (hok : measuresStabilizerOn supp anc target sched = true) :
    measuresStabilizer anc target sched = true := by
  unfold measuresStabilizerOn at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨hcliff, hnt⟩, heqZ⟩, heqX⟩
  have hneAnc : ∀ i : Fin n, Pauli.memFin i supp = false → i ≠ anc := by
    intro i hi heq; subst heq; rw [hi] at hanc; cases hanc
  have hZ : conjCircuitBack sched (Pauli.singleZ anc) = Pauli.mul target (Pauli.singleZ anc) := by
    apply Pauli.eqOn_sound supp _ _ heqZ
    intro i hi
    have hback := conjCircuitBack_preserves_outside supp sched (Pauli.singleZ anc) hsched i hi
    rcases htarg i hi with ⟨htx, htz⟩
    have hne := beq_false_of_ne (hneAnc i hi)
    rw [hback.1, hback.2]
    simp [Pauli.mul, Pauli.singleZ, htx, htz, hne]
  have hX : conjCircuitBack sched (Pauli.singleX anc) = Pauli.singleX anc := by
    apply Pauli.eqOn_sound supp _ _ heqX
    intro i hi
    exact conjCircuitBack_preserves_outside supp sched (Pauli.singleX anc) hsched i hi
  unfold measuresStabilizer
  simp only [hcliff, hnt, Bool.true_and]
  have hbZ : (conjCircuitBack sched (Pauli.singleZ anc) == Pauli.mul target (Pauli.singleZ anc)) = true :=
    (Pauli.eqBool_eq_true_iff _ _).mpr hZ
  have hbX : (conjCircuitBack sched (Pauli.singleX anc) == Pauli.singleX anc) = true :=
    (Pauli.eqBool_eq_true_iff _ _).mpr hX
  simp [hbZ, hbX]

/-- Active-support hook-error freedom predicate (`O(|supp|)` per fault site, exact whenever
    all schedule gates and local group elements are supported inside `supp`). -/
def faultHookSafeOn {n : Nat} (supp : List (Fin n)) (logicalAxis : List (Fin n))
    (localGroup : List (Pauli n)) (dataErr : Pauli n) : Bool :=
  let weighted := localGroup.map fun g =>
    let rep := Pauli.mul dataErr g
    (rep, rep.weightOn supp)
  let wMin := weighted.foldl (fun best rw => Nat.min best rw.2) (dataErr.weightOn supp)
  weighted.all fun rw =>
    if rw.2 == wMin then
      decide (rw.1.weightOn logicalAxis ≤ 1)
    else
      true

def hookErrorFreeOn {n : Nat} (supp : List (Fin n)) (logicalAxis : List (Fin n))
    (ancs : List (Fin n)) (localGroup : List (Pauli n)) (sched : Circuit n) : Bool :=
  (List.range (sched.length + 1)).all fun pos =>
    ancs.all fun anc =>
      allSinglePaulis.all fun pt =>
        let dataErr := (propagateFault sched pos anc pt).clearQubits ancs
        faultHookSafeOn supp logicalAxis localGroup dataErr

/-! ## Helper Builders for Stabilizer Extraction Circuits -/

/-- Standard Z-stabilizer extraction schedule: `CX d_1 anc, ..., CX d_w anc`. -/
def zExtractSched {n : Nat} (anc : Fin n) (datas : List (Fin n)) : Circuit n :=
  datas.map (fun d => Gate.CX d anc)

/-- Standard X-stabilizer extraction schedule: `H anc, CX anc d_1, ..., CX anc d_w, H anc`. -/
def xExtractSched {n : Nat} (anc : Fin n) (datas : List (Fin n)) : Circuit n :=
  [Gate.H anc] ++ datas.map (fun d => Gate.CX anc d) ++ [Gate.H anc]

/-! ## Demo 1: Distance-5 Rotated Surface Code — Dead-Qubit Weight-6 Super-Stabilizer Surgery

  26-qubit patch:
  - 25 data qubits arranged on a 5×5 grid: `q(r, c) = 5*r + c` (`0..24`).
  - Bulk center data qubit `(2, 2) = 12` is DEAD.
  - Ancilla qubit `25` measures the deformed weight-6 super-stabilizer.

  Dead qubit `(2, 2) = 12` merges:
  - NW `Z`-plaquette `(1,1)` + SE `Z`-plaquette `(2,2)` → weight-6 `Z` super-stabilizer:
      `z0=(1,1)=6, z1=(1,2)=7, z2=(2,1)=11, z3=(2,3)=13, z4=(3,2)=17, z5=(3,3)=18`
    with local weight-3 gauge operators `gZNW = {6, 7, 11}` and `gZSE = {13, 17, 18}`.
  - NE `X`-plaquette `(1,2)` + SW `X`-plaquette `(2,1)` → weight-6 `X` super-stabilizer:
      `x0=(1,2)=7, x1=(1,3)=8, x2=(2,3)=13, x3=(2,1)=11, x4=(3,1)=16, x5=(3,2)=17`
    with local weight-3 gauge operators `gXNE = {7, 8, 13}` and `gXSW = {11, 16, 17}`.

  Minimum-weight logical operators crossing the hole (weight `d - 1 = 4`):
  - Vertical `Z_L`: column 2 skipping `(2,2)` = `[(0,2)=2, (1,2)=7, (3,2)=17, (4,2)=22]`.
  - Horizontal `X_L`: row 2 skipping `(2,2)` = `[(2,0)=10, (2,1)=11, (2,3)=13, (2,4)=14]`.
-/

namespace SurfaceCodeD5

abbrev N : Nat := 26

def anc : Fin N := ⟨25, by decide⟩

-- Z super-stabilizer data qubits around dead qubit (2,2) = 12
def z0 : Fin N := ⟨6,  by decide⟩ -- (1, 1) NW-NW
def z1 : Fin N := ⟨7,  by decide⟩ -- (1, 2) NW-NE  [on vertical Z_L]
def z2 : Fin N := ⟨11, by decide⟩ -- (2, 1) NW-SW
def z3 : Fin N := ⟨13, by decide⟩ -- (2, 3) SE-NE
def z4 : Fin N := ⟨17, by decide⟩ -- (3, 2) SE-SW  [on vertical Z_L]
def z5 : Fin N := ⟨18, by decide⟩ -- (3, 3) SE-SE

-- X super-stabilizer data qubits around dead qubit (2,2) = 12
def x0 : Fin N := ⟨7,  by decide⟩ -- (1, 2) NE-NW
def x1 : Fin N := ⟨8,  by decide⟩ -- (1, 3) NE-NE
def x2 : Fin N := ⟨13, by decide⟩ -- (2, 3) NE-SE  [on horizontal X_L]
def x3 : Fin N := ⟨11, by decide⟩ -- (2, 1) SW-NW  [on horizontal X_L]
def x4 : Fin N := ⟨16, by decide⟩ -- (3, 1) SW-SW
def x5 : Fin N := ⟨17, by decide⟩ -- (3, 2) SW-SE

-- Remaining qubits along the two weight-4 minimum logical strings
def zTop : Fin N := ⟨2,  by decide⟩ -- (0, 2)
def zBot : Fin N := ⟨22, by decide⟩ -- (4, 2)
def xLft : Fin N := ⟨10, by decide⟩ -- (2, 0)
def xRgt : Fin N := ⟨14, by decide⟩ -- (2, 4)

-- Target weight-6 super-stabilizers and local gauge groups
def gZNW : Pauli N := Pauli.ofZSupport [z0, z1, z2]
def gZSE : Pauli N := Pauli.ofZSupport [z3, z4, z5]
def superStabZ : Pauli N := Pauli.ofZSupport [z0, z1, z2, z3, z4, z5]
def superZGroup : List (Pauli N) := [Pauli.id N, gZNW, gZSE, superStabZ]

def gXNE : Pauli N := Pauli.ofXSupport [x0, x1, x2]
def gXSW : Pauli N := Pauli.ofXSupport [x3, x4, x5]
def superStabX : Pauli N := Pauli.ofXSupport [x0, x1, x2, x3, x4, x5]
def superXGroup : List (Pauli N) := [Pauli.id N, gXNE, gXSW, superStabX]

-- Minimum-weight logical axes and logical operators crossing the dead qubit
def logicalZAxis : List (Fin N) := [zTop, z1, z4, zBot]
def logicalZOp : Pauli N := Pauli.ofZSupport logicalZAxis

def logicalXAxis : List (Fin N) := [xLft, x3, x2, xRgt]
def logicalXOp : Pauli N := Pauli.ofXSupport logicalXAxis

/-- Algebraic validity of the merged weight-6 super-stabilizers:
    they commute with each other and with both deformed logical operators! -/
theorem super_stabilizers_commute :
    Pauli.commutes superStabZ superStabX = true ∧
    Pauli.commutes superStabZ logicalXOp = true ∧
    Pauli.commutes superStabX logicalZOp = true := by
  decide

/-! ### Weight-6 Z Super-Stabilizer: BAD vs GOOD CNOT Schedules -/

/-- NAIVE / BAD Schedule #1 (clockwise perimeter around dead qubit `(2,2)`):
    `z1 -> z3 -> z5 -> z4 -> z2 -> z0`. -/
def badSuperSchedule : Circuit N :=
  zExtractSched anc [z1, z3, z5, z4, z2, z0]

/-- NAIVE / BAD Schedule #2 (Manhattan nearest-to-dead-qubit first):
    `z1 -> z4 -> z2 -> z3 -> z0 -> z5`. -/
def badSuperScheduleNearest : Circuit N :=
  zExtractSched anc [z1, z4, z2, z3, z0, z5]

/-- REPAIRED / GOOD Schedule (gauge-aligned NW-then-SE Z-order):
    `z0 -> z1 -> z2 -> z3 -> z4 -> z5`. -/
def goodSuperSchedule : Circuit N :=
  zExtractSched anc [z0, z1, z2, z3, z4, z5]

/-- BAD clockwise schedule STILL measures the exact weight-6 stabilizer!
    (A unitary/stabilizer-only verifier would accept this buggy circuit!) -/
theorem badSuperSchedule_measures :
    measuresStabilizer anc superStabZ badSuperSchedule = true := by
  decide

/-- BAD clockwise schedule FAILS `hookErrorFree` AND FAILS `preservesLogicalDistance`! -/
theorem badSuperSchedule_fails_hook_check :
    hookErrorFree logicalZAxis [anc] superZGroup badSuperSchedule = false ∧
    preservesLogicalDistance logicalZOp [anc] superZGroup badSuperSchedule = false := by
  decide

/-- Explicit hook-error counterexample witness for `badSuperSchedule`:
    A single `Z` fault on `anc` at position 3 (midpoint of clockwise schedule) propagates
    to data error `{z4, z2, z0}`, which modulo local gauge `gZNW` equals `{z1, z4}` —
    weight 2 directly on `logicalZAxis`, slashing remaining `logicalZOp` weight from 4 to 2! -/
theorem badSuperSchedule_hook_witness :
    let dataErr := (propagateFault badSuperSchedule 3 anc .Z).clearQubit anc
    let reduced := Pauli.mul dataErr gZNW
    reduced = Pauli.ofZSupport [z1, z4] ∧
    reduced.weightOn logicalZAxis = 2 ∧
    (Pauli.mul logicalZOp reduced).weight = 2 := by
  decide

/-- BAD nearest-neighbor schedule ALSO measures `superStabZ` yet fails hook-error checks
    even modulo `[id, superStabZ]` alone (no gauge reduction needed!). -/
theorem badSuperScheduleNearest_measures_yet_hooks :
    measuresStabilizer anc superStabZ badSuperScheduleNearest = true ∧
    hookErrorFree logicalZAxis [anc] [Pauli.id N, superStabZ] badSuperScheduleNearest = false ∧
    preservesLogicalDistance logicalZOp [anc] [Pauli.id N, superStabZ] badSuperScheduleNearest = false := by
  decide

/-- REPAIRED `goodSuperSchedule` measures the EXACT SAME weight-6 stabilizer
    AND is 100% `hookErrorFree` AND `preservesLogicalDistance` across all 21 fault sites
    and all 4 local gauge elements! -/
theorem goodSuperSchedule_verified :
    measuresStabilizer anc superStabZ goodSuperSchedule = true ∧
    hookErrorFree logicalZAxis [anc] superZGroup goodSuperSchedule = true ∧
    preservesLogicalDistance logicalZOp [anc] superZGroup goodSuperSchedule = true := by
  decide

/-! ### Weight-6 X Super-Stabilizer: BAD vs GOOD CNOT Schedules -/

/-- NAIVE / BAD X super-stabilizer schedule (row-major sweep across the hole):
    `x0 -> x1 -> x3 -> x2 -> x4 -> x5`. -/
def badSuperScheduleX : Circuit N :=
  xExtractSched anc [x0, x1, x3, x2, x4, x5]

/-- REPAIRED / GOOD X super-stabilizer schedule (gauge-aligned NE-then-SW N-order):
    `x0 -> x1 -> x2 -> x3 -> x4 -> x5`. -/
def goodSuperScheduleX : Circuit N :=
  xExtractSched anc [x0, x1, x2, x3, x4, x5]

/-- BAD row-major X schedule measures `superStabX`, yet fails hook-error & distance checks
    (midpoint `X` fault at `pos = 4` creates `{x2, x3}` mod `gXNE`, cutting `X_L` distance!). -/
theorem badSuperScheduleX_measures_yet_hooks :
    measuresStabilizer anc superStabX badSuperScheduleX = true ∧
    hookErrorFree logicalXAxis [anc] superXGroup badSuperScheduleX = false ∧
    preservesLogicalDistance logicalXOp [anc] superXGroup badSuperScheduleX = false := by
  decide

/-- REPAIRED `goodSuperScheduleX` measures `superStabX` AND is 100% hook-error-free! -/
theorem goodSuperScheduleX_verified :
    measuresStabilizer anc superStabX goodSuperScheduleX = true ∧
    hookErrorFree logicalXAxis [anc] superXGroup goodSuperScheduleX = true ∧
    preservesLogicalDistance logicalXOp [anc] superXGroup goodSuperScheduleX = true := by
  decide

/-! ### Standard Weight-4 Bulk Plaquette Sanity Check (N-order vs Z-order) -/

def pNW : Fin N := ⟨0, by decide⟩ -- (0, 0)
def pNE : Fin N := ⟨1, by decide⟩ -- (0, 1)
def pSW : Fin N := ⟨5, by decide⟩ -- (1, 0)
def pSE : Fin N := ⟨6, by decide⟩ -- (1, 1)

def bulkZTarget : Pauli N := Pauli.ofZSupport [pNW, pNE, pSW, pSE]
def col0Axis : List (Fin N) := [⟨0, by decide⟩, ⟨5, by decide⟩, ⟨10, by decide⟩, ⟨15, by decide⟩, ⟨20, by decide⟩]
def col0LogicalZ : Pauli N := Pauli.ofZSupport col0Axis

def badBulkZSched : Circuit N := zExtractSched anc [pNW, pSW, pNE, pSE] -- N-order (vertical hook!)
def goodBulkZSched : Circuit N := zExtractSched anc [pNW, pNE, pSW, pSE] -- Z-order (horizontal hook!)

theorem bulk_plaquette_n_vs_z_order :
    measuresStabilizer anc bulkZTarget badBulkZSched = true ∧
    hookErrorFree col0Axis [anc] [Pauli.id N, bulkZTarget] badBulkZSched = false ∧
    preservesLogicalDistance col0LogicalZ [anc] [Pauli.id N, bulkZTarget] badBulkZSched = false ∧
    measuresStabilizer anc bulkZTarget goodBulkZSched = true ∧
    hookErrorFree col0Axis [anc] [Pauli.id N, bulkZTarget] goodBulkZSched = true ∧
    preservesLogicalDistance col0LogicalZ [anc] [Pauli.id N, bulkZTarget] goodBulkZSched = true := by
  decide

/-- Axis-free form of the surface-code result: modulo the 4-element local gauge group, every
    single ancilla Pauli fault during the gauge-aligned schedules leaves a data error of weight
    at most 1, while the rejected schedules admit a weight-2 residual error. -/
theorem super_schedules_max_residual_weight :
    maxResidualWeight [anc] superZGroup goodSuperSchedule = 1 ∧
    maxResidualWeight [anc] superZGroup badSuperSchedule = 2 ∧
    maxResidualWeight [anc] superXGroup goodSuperScheduleX = 1 ∧
    maxResidualWeight [anc] superXGroup badSuperScheduleX = 2 := by
  decide +kernel

end SurfaceCodeD5

/-! ## Demo 2: IBM Bivariate Bicycle `[[144, 12, 12]]` Gross Code qLDPC Weight-6 Check (146 Qubits)

  Gross-code geometry following Bravyi et al. (Nature 2024): `ℓ = 12, m = 6`, `n = 2ℓm = 144` data
  qubits, plus 2 check ancillas, so the register has 146 qubits.  Only the two checks listed
  below are written out, by hand; the code itself (check matrices, logicals, `k`, `d`) is not
  constructed in Lean, and each theorem touches one check and its ancilla:
  - `L`-block qubit `(i, j)` → index `6 * (i % 12) + (j % 6)` (`0..71`)
  - `R`-block qubit `(i, j)` → index `72 + 6 * (i % 12) + (j % 6)` (`72..143`)
  - Polynomials: `A = x^3 + y + y^2`, `B = y^3 + x + x^2`.
  - Weight-6 `X`-check at `(0, 0)`:
      `L(3,0)=18, L(0,1)=1, L(0,2)=2` and `R(0,3)=75, R(1,0)=78, R(2,0)=84`.
  - Overlapping weight-6 `Z`-check at `(3, 3)`:
      `L(3,0)=18, L(2,3)=15, L(1,3)=9` and `R(0,3)=75, R(3,2)=92, R(3,1)=91`.
-/

namespace GrossCode144

abbrev N : Nat := 146

def ancX : Fin N := ⟨144, by decide⟩
def ancZ : Fin N := ⟨145, by decide⟩

-- Weight-6 X-check at (0, 0): A = x^3 + y + y^2 on L, B = y^3 + x + x^2 on R
def gx_L_x3 : Fin N := ⟨18, by decide⟩ -- L(3, 0)
def gx_L_y1 : Fin N := ⟨1,  by decide⟩ -- L(0, 1)
def gx_L_y2 : Fin N := ⟨2,  by decide⟩ -- L(0, 2)
def gx_R_y3 : Fin N := ⟨75, by decide⟩ -- R(0, 3)
def gx_R_x1 : Fin N := ⟨78, by decide⟩ -- R(1, 0)
def gx_R_x2 : Fin N := ⟨84, by decide⟩ -- R(2, 0)

def grossXData : List (Fin N) :=
  [gx_L_x3, gx_L_y1, gx_L_y2, gx_R_y3, gx_R_x1, gx_R_x2]

def grossX0 : Pauli N :=
  Pauli.ofXSupport grossXData

def grossXSupp : List (Fin N) := ancX :: grossXData

-- Overlapping weight-6 Z-check at (3, 3): B^T on L, A^T on R (overlaps grossX0 on L(3,0) & R(0,3))
def gz_L_1 : Fin N := ⟨18, by decide⟩ -- L(3, 0)  [shared with grossX0]
def gz_L_2 : Fin N := ⟨15, by decide⟩ -- L(2, 3)
def gz_L_3 : Fin N := ⟨9,  by decide⟩ -- L(1, 3)
def gz_R_1 : Fin N := ⟨75, by decide⟩ -- R(0, 3)  [shared with grossX0]
def gz_R_2 : Fin N := ⟨92, by decide⟩ -- R(3, 2)
def gz_R_3 : Fin N := ⟨91, by decide⟩ -- R(3, 1)

def grossZData : List (Fin N) :=
  [gz_L_1, gz_L_2, gz_L_3, gz_R_1, gz_R_2, gz_R_3]

def grossZ_3_3 : Pauli N :=
  Pauli.ofZSupport grossZData

def grossZSupp : List (Fin N) := ancZ :: grossZData

-- L-block y-cycle axis at i = 0: {L(0,0), L(0,1), L(0,2), L(0,3), L(0,4), L(0,5)}
def yCycleAxis : List (Fin N) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
   ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]

/-- Naive block-grouped schedule puts `{L(0,1), L(0,2)}` adjacent at the start,
    creating a weight-2 hook error along `yCycleAxis`! -/
def badGrossXSchedule : Circuit N :=
  xExtractSched ancX [gx_L_y1, gx_L_y2, gx_L_x3, gx_R_y3, gx_R_x1, gx_R_x2]

/-- Interleaved L/R schedule (separating `L(0,1)` at step 1 and `L(0,2)` at step 6)
    eliminates the weight-2 y-cycle hook error while extracting the identical weight-6 check! -/
def goodGrossXSchedule : Circuit N :=
  xExtractSched ancX [gx_L_y1, gx_R_y3, gx_L_x3, gx_R_x1, gx_R_x2, gx_L_y2]

/-- Standard weight-6 Z-check extraction schedule on 146 qubits. -/
def goodGrossZSchedule : Circuit N :=
  zExtractSched ancZ [gz_L_1, gz_R_1, gz_L_2, gz_R_2, gz_L_3, gz_R_3]

private theorem grossX0_outside (i : Fin N) (h : Pauli.memFin i grossXSupp = false) :
    grossX0.xMask i = false ∧ grossX0.zMask i = false := by
  simp only [grossXSupp, Pauli.memFin, Bool.or_eq_false_iff] at h
  exact Pauli.ofXSupport_outside grossXData i h.2

private theorem grossZ_3_3_outside (i : Fin N) (h : Pauli.memFin i grossZSupp = false) :
    grossZ_3_3.xMask i = false ∧ grossZ_3_3.zMask i = false := by
  simp only [grossZSupp, Pauli.memFin, Bool.or_eq_false_iff] at h
  exact Pauli.ofZSupport_outside grossZData i h.2

/-- Exact 146-qubit stabilizer commutation: overlapping Gross-code X-check `(0,0)` and
    Z-check `(3,3)` share `{L(3,0)=18, R(0,3)=75}` and commute! -/
theorem gross_code_144_checks_commute :
    Pauli.commutes grossX0 grossZ_3_3 = true := by
  rw [Pauli.commutes_eq_of_support grossXData grossX0 grossZ_3_3 (by decide)]
  · decide
  · intro i hi
    rcases Pauli.ofXSupport_outside grossXData i hi with ⟨hx, hz⟩
    simp [Pauli.sympBit, grossX0, hx, hz]

/-- Exact 146-qubit stabilizer extraction verification for `badGrossXSchedule`,
    `goodGrossXSchedule`, and `goodGrossZSchedule` (lifted from O(7) active support
    to the full 146-qubit Hilbert space via `measuresStabilizerOn_sound`). -/
theorem gross_code_144_measures :
    measuresStabilizer ancX grossX0 badGrossXSchedule = true ∧
    measuresStabilizer ancX grossX0 goodGrossXSchedule = true ∧
    measuresStabilizer ancZ grossZ_3_3 goodGrossZSchedule = true := by
  refine ⟨?_, ?_, ?_⟩
  · exact measuresStabilizerOn_sound grossXSupp ancX grossX0 badGrossXSchedule
      (by decide) grossX0_outside (by decide) (by decide)
  · exact measuresStabilizerOn_sound grossXSupp ancX grossX0 goodGrossXSchedule
      (by decide) grossX0_outside (by decide) (by decide)
  · exact measuresStabilizerOn_sound grossZSupp ancZ grossZ_3_3 goodGrossZSchedule
      (by decide) grossZ_3_3_outside (by decide) (by decide)

/-- Fault-propagation & hook-error verification on the 146-qubit IBM Gross code:
    `badGrossXSchedule` (block-grouped) FAILS `hookErrorFreeOn` on `yCycleAxis`
    (midpoint X-fault propagates to `{L(0,1), L(0,2)}` of weight 2 on `yCycleAxis`),
    while `goodGrossXSchedule` (L/R interleaved) passes at all fault sites.
    CAVEAT: `yCycleAxis` is not a logical operator of the Gross code, and with other axis
    choices (e.g. an R-block column) the "good" order fails the same predicate.  See
    `gross_x_check_max_residual_weight` for the axis-free comparison (3 vs 3). -/
theorem gross_code_144_hook_verified :
    hookErrorFreeOn grossXSupp yCycleAxis [ancX] [Pauli.id N, grossX0] badGrossXSchedule = false ∧
    hookErrorFreeOn grossXSupp yCycleAxis [ancX] [Pauli.id N, grossX0] goodGrossXSchedule = true := by
  decide

/-- Honest scope note, machine-checked: for a single weight-6 Gross-code check measured with
    one ancilla, BOTH CNOT orders leave a worst-case residual data error of weight 3 (modulo
    the check itself) under a single ancilla fault.  `gross_code_144_hook_verified` therefore
    distinguishes the two orders only relative to the hand-chosen qubit list `yCycleAxis`
    (which is not a logical operator of the Gross code); it is not a statement about the
    circuit-level distance of the full 144-check syndrome-extraction circuit. -/
theorem gross_x_check_max_residual_weight :
    maxResidualWeight [ancX] [Pauli.id N, grossX0] goodGrossXSchedule = 3 ∧
    maxResidualWeight [ancX] [Pauli.id N, grossX0] badGrossXSchedule = 3 := by
  decide +kernel

/-- R-block column `{R(i, 0) | i < 12}`: the counterpart of `yCycleAxis` in the other block. -/
def rColumnAxis : List (Fin N) :=
  [⟨72, by decide⟩, ⟨78, by decide⟩, ⟨84, by decide⟩, ⟨90, by decide⟩, ⟨96, by decide⟩,
   ⟨102, by decide⟩, ⟨108, by decide⟩, ⟨114, by decide⟩, ⟨120, by decide⟩, ⟨126, by decide⟩,
   ⟨132, by decide⟩, ⟨138, by decide⟩]

/-- Axis dependence, machine-checked: relative to the R-block column, the L/R-interleaved
    order accepted by `gross_code_144_hook_verified` is REJECTED by the very same predicate.
    The accept/reject verdict of `hookErrorFreeOn` on a Gross check is therefore a statement
    about the chosen qubit list, not about the code. -/
theorem gross_good_schedule_fails_on_r_axis :
    hookErrorFreeOn grossXSupp rColumnAxis [ancX] [Pauli.id N, grossX0] goodGrossXSchedule
      = false := by
  decide

end GrossCode144

end QuantumJIT
