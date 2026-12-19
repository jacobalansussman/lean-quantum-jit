import QuantumJIT.Pauli
import QuantumJIT.QEC

/-!
  QuantumJIT.TwoGrossQEC: Single-Check Hook-Error Instances for the Two-Gross
  `[[288, 12, 18]]` Code and for Weight-10 Merged ("Super") Checks Around One Dead Data
  Qubit in the Gross and Two-Gross Codes.

  Pure core Lean 4.20.0 (no Mathlib, no `sorry`, no `native_decide`).

  SCOPE (same caveats as `QuantumJIT.QEC`): each namespace contains ONE X-type and ONE
  Z-type check with hand-written supports, on a register of `n_data + 2` qubits (290, 145
  and 289 qubits).  The codes themselves — parity-check matrices, the 12 logical qubits,
  the distances 12 and 18 — are not formalised.  The registers are large, but every
  computation is restricted to the ≤ 11 qubits in the support of one check and lifted
  with `measuresStabilizerOn_sound`.

  Per namespace, by kernel `decide`:
  * the X check and an overlapping Z check commute;
  * the block-grouped and the L/R-interleaved CNOT orders both satisfy
    `measuresStabilizer`;
  * `pureBlockHookFreeOn` (no single ancilla fault leaves ≥ 2 errors inside the L block
    alone or inside the R block alone; residuals mixing L and R are not counted) and
    `hookErrorFreeOn` (relative to a hand-chosen qubit list that is not shown to be a
    logical operator) reject the block-grouped order and accept the interleaved one.
  These are properties of one check's CNOT order.  They motivated the schedules simulated
  in `sim/self_healing_qldpc_bench.py`; they do not certify the distance or the logical
  error rate of those circuits.

  Geometry (Bravyi et al., Nature 627, 778 (2024)): Two-Gross `ℓ = 12, m = 12`,
  `A = x³ + y² + y⁷`, `B = y³ + x + x²`.  The Gross dead-qubit namespace below indexes
  qubits with `ℓ = 6, m = 12` and `A = x³ + y + y²`, `B = y³ + x + x²` (the convention of
  `sim/self_healing_qldpc_bench.py`), whereas `QuantumJIT.QEC` and the paper of Bravyi et
  al. use `ℓ = 12, m = 6`.  The two are the same code up to exchanging x ↔ y and the L/R
  blocks, but qubit indices are NOT interchangeable between the two files.
-/

namespace QuantumJIT

/-! ## Pure-Block Hook-Error Freedom Predicate (Arbitrary-Weight Bivariate Bicycle qLDPC) -/

/-- A data error `dataErr` is free of pure-block weight-`≥ maxPure + 1` hooks on active
    support `supp` (partitioned into L-block `q.val < leftCut` and R-block `q.val ≥ leftCut`)
    modulo `localGroup` if every minimum-weight coset representative that lies purely inside
    a single block (all L or all R) has total weight `≤ maxPure`. -/
def faultPureBlockHookSafeOn {n : Nat} (supp : List (Fin n)) (leftCut : Nat)
    (maxPure : Nat) (localGroup : List (Pauli n)) (dataErr : Pauli n) : Bool :=
  let weighted := localGroup.map fun g =>
    let rep := Pauli.mul dataErr g
    (rep, rep.weightOn supp)
  let wMin := weighted.foldl (fun best rw => Nat.min best rw.2) (dataErr.weightOn supp)
  let leftSupp := supp.filter fun q => q.val < leftCut
  let rightSupp := supp.filter fun q => leftCut ≤ q.val
  weighted.all fun rw =>
    if rw.2 == wMin then
      let wl := rw.1.weightOn leftSupp
      let wr := rw.1.weightOn rightSupp
      if wl == 0 || wr == 0 then
        decide (wl + wr ≤ maxPure)
      else
        true
    else
      true

/-- Decidable predicate verifying that NO single ancilla fault at any gate position
    `pos ∈ {0, ..., sched.length}` produces a minimum-weight data error lying purely in
    the L-block or purely in the R-block with weight `> maxPure`. -/
def pureBlockHookFreeOn {n : Nat} (supp : List (Fin n)) (leftCut : Nat)
    (maxPure : Nat) (ancs : List (Fin n)) (localGroup : List (Pauli n))
    (sched : Circuit n) : Bool :=
  (List.range (sched.length + 1)).all fun pos =>
    ancs.all fun anc =>
      allSinglePaulis.all fun pt =>
        let dataErr := (propagateFault sched pos anc pt).clearQubits ancs
        faultPureBlockHookSafeOn supp leftCut maxPure localGroup dataErr

/-! ## Certificate 1: 290-Qubit IBM Two-Gross `[[288, 12, 18]]` Code

  Geometry (`ℓ = 12, m = 12`, `n = 2ℓm = 288` data + `2` ancillas = `290` qubits):
  - `L(i, j) = 12 * (i % 12) + (j % 12)` (`0..143`)
  - `R(i, j) = 144 + 12 * (i % 12) + (j % 12)` (`144..287`)
  - `A = x^3 + y^2 + y^7`, `B = y^3 + x + x^2`.
-/

namespace TwoGrossCode288

abbrev N : Nat := 290

def ancX : Fin N := ⟨288, by decide⟩
def ancZ : Fin N := ⟨289, by decide⟩

-- Weight-6 X-check at (0, 0): A = x^3 + y^2 + y^7 on L, B = y^3 + x + x^2 on R
def x_L_x3 : Fin N := ⟨36,  by decide⟩ -- L(3, 0)
def x_L_y2 : Fin N := ⟨2,   by decide⟩ -- L(0, 2)
def x_L_y7 : Fin N := ⟨7,   by decide⟩ -- L(0, 7)
def x_R_y3 : Fin N := ⟨147, by decide⟩ -- R(0, 3)
def x_R_x1 : Fin N := ⟨156, by decide⟩ -- R(1, 0)
def x_R_x2 : Fin N := ⟨168, by decide⟩ -- R(2, 0)

def twoGrossXData : List (Fin N) :=
  [x_L_x3, x_L_y2, x_L_y7, x_R_y3, x_R_x1, x_R_x2]

def twoGrossX0 : Pauli N :=
  Pauli.ofXSupport twoGrossXData

def twoGrossXSupp : List (Fin N) := ancX :: twoGrossXData

-- Overlapping weight-6 Z-check at (3, 3): B^T on L, A^T on R (overlaps on L(3,0)=36 & R(0,3)=147)
def z_L_1 : Fin N := ⟨36,  by decide⟩ -- L(3, 0)  [shared with twoGrossX0]
def z_L_2 : Fin N := ⟨27,  by decide⟩ -- L(2, 3)
def z_L_3 : Fin N := ⟨15,  by decide⟩ -- L(1, 3)
def z_R_1 : Fin N := ⟨147, by decide⟩ -- R(0, 3)  [shared with twoGrossX0]
def z_R_2 : Fin N := ⟨181, by decide⟩ -- R(3, 1)
def z_R_3 : Fin N := ⟨188, by decide⟩ -- R(3, 8)

def twoGrossZData : List (Fin N) :=
  [z_L_1, z_L_2, z_L_3, z_R_1, z_R_2, z_R_3]

def twoGrossZ_3_3 : Pauli N :=
  Pauli.ofZSupport twoGrossZData

def twoGrossZSupp : List (Fin N) := ancZ :: twoGrossZData

-- L-block y-cycle axis at i = 0: {L(0,0), ..., L(0,11)}
def yCycleAxis : List (Fin N) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
   ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩]

/-- NAIVE / BAD block-grouped schedule: all L-block CNOTs first, then all R-block CNOTs.
    Creates a weight-2 hook on `yCycleAxis` (`{L(0,2), L(0,7)}`) AND a pure-L weight-3
    hook (`{L(0,2), L(0,7), L(3,0)}`)! -/
def badTwoGrossXSchedule : Circuit N :=
  xExtractSched ancX [x_L_y2, x_L_y7, x_L_x3, x_R_y3, x_R_x1, x_R_x2]

/-- CP-SAT L/R-interleaved GOOD schedule (`L, R, L, R, L, R`): strictly alternates L and R
    blocks and separates `L(0,2)` and `L(0,7)` across the cycle! -/
def goodTwoGrossXSchedule : Circuit N :=
  xExtractSched ancX [x_L_y2, x_R_y3, x_L_x3, x_R_x1, x_L_y7, x_R_x2]

/-- CP-SAT L/R-interleaved Z-check extraction schedule on 290 qubits. -/
def goodTwoGrossZSchedule : Circuit N :=
  zExtractSched ancZ [z_R_1, z_L_1, z_R_2, z_L_2, z_R_3, z_L_3]

private theorem twoGrossX0_outside (i : Fin N) (h : Pauli.memFin i twoGrossXSupp = false) :
    twoGrossX0.xMask i = false ∧ twoGrossX0.zMask i = false := by
  simp only [twoGrossXSupp, Pauli.memFin, Bool.or_eq_false_iff] at h
  exact Pauli.ofXSupport_outside twoGrossXData i h.2

private theorem twoGrossZ_3_3_outside (i : Fin N) (h : Pauli.memFin i twoGrossZSupp = false) :
    twoGrossZ_3_3.xMask i = false ∧ twoGrossZ_3_3.zMask i = false := by
  simp only [twoGrossZSupp, Pauli.memFin, Bool.or_eq_false_iff] at h
  exact Pauli.ofZSupport_outside twoGrossZData i h.2

/-- Exact 290-qubit stabilizer commutation: overlapping Two-Gross X-check `(0,0)` and
    Z-check `(3,3)` share `{L(3,0)=36, R(0,3)=147}` and commute! -/
theorem two_gross_288_checks_commute :
    Pauli.commutes twoGrossX0 twoGrossZ_3_3 = true := by
  rw [Pauli.commutes_eq_of_support twoGrossXData twoGrossX0 twoGrossZ_3_3 (by decide)]
  · decide
  · intro i hi
    rcases Pauli.ofXSupport_outside twoGrossXData i hi with ⟨hx, hz⟩
    simp [Pauli.sympBit, twoGrossX0, hx, hz]

/-- Exact 290-qubit stabilizer measurement verification lifted from O(7) active support
    to the full `2^290`-dimensional Hilbert space via `measuresStabilizerOn_sound`. -/
theorem two_gross_288_measures :
    measuresStabilizer ancX twoGrossX0 badTwoGrossXSchedule = true ∧
    measuresStabilizer ancX twoGrossX0 goodTwoGrossXSchedule = true ∧
    measuresStabilizer ancZ twoGrossZ_3_3 goodTwoGrossZSchedule = true := by
  refine ⟨?_, ?_, ?_⟩
  · exact measuresStabilizerOn_sound twoGrossXSupp ancX twoGrossX0 badTwoGrossXSchedule
      (by decide) twoGrossX0_outside (by decide) (by decide)
  · exact measuresStabilizerOn_sound twoGrossXSupp ancX twoGrossX0 goodTwoGrossXSchedule
      (by decide) twoGrossX0_outside (by decide) (by decide)
  · exact measuresStabilizerOn_sound twoGrossZSupp ancZ twoGrossZ_3_3 goodTwoGrossZSchedule
      (by decide) twoGrossZ_3_3_outside (by decide) (by decide)

/-- Exact hook-error separation on the 290-qubit IBM Two-Gross `[[288, 12, 18]]` code:
    `badTwoGrossXSchedule` FAILS both `hookErrorFreeOn` and `pureBlockHookFreeOn` (maxPure=2),
    while `goodTwoGrossXSchedule` PASSES both (even with maxPure=1: zero pure-block hooks of
    weight ≥ 2!) across all 27 fault injection sites! -/
theorem two_gross_288_hook_verified :
    hookErrorFreeOn twoGrossXSupp yCycleAxis [ancX] [Pauli.id N, twoGrossX0] badTwoGrossXSchedule = false ∧
    pureBlockHookFreeOn twoGrossXData 144 2 [ancX] [Pauli.id N, twoGrossX0] badTwoGrossXSchedule = false ∧
    hookErrorFreeOn twoGrossXSupp yCycleAxis [ancX] [Pauli.id N, twoGrossX0] goodTwoGrossXSchedule = true ∧
    pureBlockHookFreeOn twoGrossXData 144 1 [ancX] [Pauli.id N, twoGrossX0] goodTwoGrossXSchedule = true := by
  decide

end TwoGrossCode288

/-! ## Certificate 2: 145-Qubit Gross Dead-Qubit Weight-10 Super-Stabilizer Surgery (`n = 143`)

  Removing dead qubit `q0 = L(0, 0)` from IBM Gross (indexed here with `ℓ = 6, m = 12`; see the module header; `A = x^3 + y + y^2`,
  `B = y^3 + x + x^2`):
  - Live data qubits: `0..142` (`L`-block = `0..70`, `R`-block = `71..142`; `leftCut = 71`).
  - Ancillas: `ancX = 143`, `ancZ = 144` (`N = 145` qubits total).
  - Weight-10 X super-stabilizer `superX` = `X(3, 0) ⊕ X(0, 11)` (4 L + 6 R live qubits).
  - Adjacent surviving healthy weight-6 Z-check `adjZ` = `Z(0, 4)` (overlaps `superX` on `{0, 73}`).
  - Dual weight-10 Z super-stabilizer `superZ` = `Z(0, 3) ⊕ Z(1, 0)` (overlaps `superX` on
    `{73, 94, 110, 119}` — 4 qubits, even!).
-/

namespace GrossDead1Surgery143

abbrev N : Nat := 145
abbrev leftCut : Nat := 71

def ancX : Fin N := ⟨143, by decide⟩
def ancZ : Fin N := ⟨144, by decide⟩

-- Weight-10 X super-stabilizer support (4 L-block, 6 R-block)
def sx_L0 : Fin N := ⟨0,   by decide⟩ -- orig L(0, 1)
def sx_L1 : Fin N := ⟨36,  by decide⟩ -- orig L(3, 1)
def sx_L2 : Fin N := ⟨37,  by decide⟩ -- orig L(3, 2)
def sx_L3 : Fin N := ⟨46,  by decide⟩ -- orig L(3, 11)
def sx_R0 : Fin N := ⟨73,  by decide⟩ -- orig R(0, 2)
def sx_R1 : Fin N := ⟨94,  by decide⟩ -- orig R(1, 11)
def sx_R2 : Fin N := ⟨106, by decide⟩ -- orig R(2, 11)
def sx_R3 : Fin N := ⟨110, by decide⟩ -- orig R(3, 3)
def sx_R4 : Fin N := ⟨119, by decide⟩ -- orig R(4, 0)
def sx_R5 : Fin N := ⟨131, by decide⟩ -- orig R(5, 0)

def superXData : List (Fin N) :=
  [sx_L0, sx_L1, sx_L2, sx_L3, sx_R0, sx_R1, sx_R2, sx_R3, sx_R4, sx_R5]

def superX : Pauli N := Pauli.ofXSupport superXData
def superXSupp : List (Fin N) := ancX :: superXData

-- Adjacent surviving healthy weight-6 Z-check Z(0, 4) (overlaps superX on {0, 73})
def adjZData : List (Fin N) :=
  [⟨0, by decide⟩, ⟨51, by decide⟩, ⟨63, by decide⟩,
   ⟨73, by decide⟩, ⟨74, by decide⟩, ⟨111, by decide⟩]

def adjZ : Pauli N := Pauli.ofZSupport adjZData

-- Dual weight-10 Z super-stabilizer Z(0, 3) ⊕ Z(1, 0) (overlaps superX on {73, 94, 110, 119})
def superZData : List (Fin N) :=
  [⟨20, by decide⟩, ⟨50, by decide⟩, ⟨59, by decide⟩, ⟨62, by decide⟩,
   ⟨72, by decide⟩, ⟨73, by decide⟩, ⟨93, by decide⟩, ⟨94, by decide⟩,
   ⟨110, by decide⟩, ⟨119, by decide⟩]

def superZ : Pauli N := Pauli.ofZSupport superZData
def superZSupp : List (Fin N) := ancZ :: superZData

-- Local L-block row-3 y-cycle axis containing {L(3,1)=36, L(3,2)=37}
def row3Axis : List (Fin N) := [sx_L1, sx_L2]

/-- NAIVE / BAD block-grouped weight-10 schedule (4 L qubits then 6 R qubits):
    midpoint faults produce weight-4 pure-L and weight-5 pure-R hook errors! -/
def badSuperXSchedule : Circuit N :=
  xExtractSched ancX [sx_L0, sx_L1, sx_L2, sx_L3, sx_R0, sx_R1, sx_R2, sx_R3, sx_R4, sx_R5]

/-- CP-SAT L/R-interleaved GOOD weight-10 schedule:
    interleaves L and R across all 10 CNOTs (`R, L, R, L, R, L, R, R, L, R`), placing
    `sx_L1` and `sx_L2` at opposite ends and eliminating ALL pure-block hooks of weight ≥ 2! -/
def goodSuperXSchedule : Circuit N :=
  xExtractSched ancX [sx_R0, sx_L1, sx_R1, sx_L0, sx_R2, sx_L3, sx_R3, sx_R4, sx_L2, sx_R5]

/-- CP-SAT L/R-interleaved weight-10 Z super-stabilizer schedule on 145 qubits. -/
def goodSuperZSchedule : Circuit N :=
  zExtractSched ancZ [⟨72, by decide⟩, ⟨20, by decide⟩, ⟨73, by decide⟩, ⟨50, by decide⟩,
                      ⟨93, by decide⟩, ⟨59, by decide⟩, ⟨94, by decide⟩, ⟨110, by decide⟩,
                      ⟨62, by decide⟩, ⟨119, by decide⟩]

private theorem superX_outside (i : Fin N) (h : Pauli.memFin i superXSupp = false) :
    superX.xMask i = false ∧ superX.zMask i = false := by
  simp only [superXSupp, Pauli.memFin, Bool.or_eq_false_iff] at h
  exact Pauli.ofXSupport_outside superXData i h.2

private theorem superZ_outside (i : Fin N) (h : Pauli.memFin i superZSupp = false) :
    superZ.xMask i = false ∧ superZ.zMask i = false := by
  simp only [superZSupp, Pauli.memFin, Bool.or_eq_false_iff] at h
  exact Pauli.ofZSupport_outside superZData i h.2

/-- Exact 145-qubit super-stabilizer commutation: weight-10 `superX` commutes with BOTH
    the adjacent healthy weight-6 `adjZ` (overlap 2) AND the dual weight-10 `superZ` (overlap 4)! -/
theorem gross_dead1_super_commutes :
    Pauli.commutes superX adjZ = true ∧
    Pauli.commutes superX superZ = true := by
  constructor
  · rw [Pauli.commutes_eq_of_support superXData superX adjZ (by decide)]
    · decide
    · intro i hi
      rcases Pauli.ofXSupport_outside superXData i hi with ⟨hx, hz⟩
      simp [Pauli.sympBit, superX, hx, hz]
  · rw [Pauli.commutes_eq_of_support superXData superX superZ (by decide)]
    · decide
    · intro i hi
      rcases Pauli.ofXSupport_outside superXData i hi with ⟨hx, hz⟩
      simp [Pauli.sympBit, superX, hx, hz]

/-- Exact full-145-qubit stabilizer measurement verification for weight-10 `superX`
    (both BAD and GOOD schedules) and weight-10 `superZ`. -/
theorem gross_dead1_super_measures :
    measuresStabilizer ancX superX badSuperXSchedule = true ∧
    measuresStabilizer ancX superX goodSuperXSchedule = true ∧
    measuresStabilizer ancZ superZ goodSuperZSchedule = true := by
  refine ⟨?_, ?_, ?_⟩
  · exact measuresStabilizerOn_sound superXSupp ancX superX badSuperXSchedule
      (by decide) superX_outside (by decide) (by decide)
  · exact measuresStabilizerOn_sound superXSupp ancX superX goodSuperXSchedule
      (by decide) superX_outside (by decide) (by decide)
  · exact measuresStabilizerOn_sound superZSupp ancZ superZ goodSuperZSchedule
      (by decide) superZ_outside (by decide) (by decide)

/-- Exact hook-error separation on the 145-qubit Gross Dead-1 weight-10 super-stabilizer:
    `badSuperXSchedule` FAILS both `pureBlockHookFreeOn` (maxPure=2) and `hookErrorFreeOn`,
    while `goodSuperXSchedule` PASSES both (even with maxPure=1: zero pure-block hooks of
    weight ≥ 2!) across all 39 fault injection sites! -/
theorem gross_dead1_super_hook_verified :
    pureBlockHookFreeOn superXData leftCut 2 [ancX] [Pauli.id N, superX] badSuperXSchedule = false ∧
    hookErrorFreeOn superXSupp row3Axis [ancX] [Pauli.id N, superX] badSuperXSchedule = false ∧
    pureBlockHookFreeOn superXData leftCut 1 [ancX] [Pauli.id N, superX] goodSuperXSchedule = true ∧
    hookErrorFreeOn superXSupp row3Axis [ancX] [Pauli.id N, superX] goodSuperXSchedule = true := by
  decide

end GrossDead1Surgery143

/-! ## Certificate 3: 289-Qubit Two-Gross Dead-Qubit Weight-10 Super-Stabilizer Surgery (`n = 287`)

  Removing dead qubit `q0 = L(0, 0)` from IBM Two-Gross (`ℓ = 12, m = 12`,
  `A = x^3 + y^2 + y^7`, `B = y^3 + x + x^2`):
  - Live data qubits: `0..286` (`L`-block = `0..142`, `R`-block = `143..286`; `leftCut = 143`).
  - Ancillas: `ancX = 287`, `ancZ = 288` (`N = 289` qubits total).
  - Weight-10 X super-stabilizer `superX` = `X(9, 0) ⊕ X(0, 10)` (4 L + 6 R live qubits).
  - Adjacent surviving healthy weight-6 Z-check `adjZ` = `Z(0, 8)` (overlaps `superX` on `{4, 144}`).
  - Dual weight-10 Z super-stabilizer `superZ` = `Z(0, 3) ⊕ Z(1, 0)` (overlaps `superX` on
    `{144, 165, 254, 263}` — 4 qubits, even!).
-/

namespace TwoGrossDead1Surgery287

abbrev N : Nat := 289
abbrev leftCut : Nat := 143

def ancX : Fin N := ⟨287, by decide⟩
def ancZ : Fin N := ⟨288, by decide⟩

-- Weight-10 X super-stabilizer support (4 L-block, 6 R-block)
def sx_L0 : Fin N := ⟨4,   by decide⟩ -- orig L(0, 5)
def sx_L1 : Fin N := ⟨45,  by decide⟩ -- orig L(3, 10)
def sx_L2 : Fin N := ⟨109, by decide⟩ -- orig L(9, 2)
def sx_L3 : Fin N := ⟨114, by decide⟩ -- orig L(9, 7)
def sx_R0 : Fin N := ⟨144, by decide⟩ -- orig R(0, 1)
def sx_R1 : Fin N := ⟨165, by decide⟩ -- orig R(1, 10)
def sx_R2 : Fin N := ⟨177, by decide⟩ -- orig R(2, 10)
def sx_R3 : Fin N := ⟨254, by decide⟩ -- orig R(9, 3)
def sx_R4 : Fin N := ⟨263, by decide⟩ -- orig R(10, 0)
def sx_R5 : Fin N := ⟨275, by decide⟩ -- orig R(11, 0)

def superXData : List (Fin N) :=
  [sx_L0, sx_L1, sx_L2, sx_L3, sx_R0, sx_R1, sx_R2, sx_R3, sx_R4, sx_R5]

def superX : Pauli N := Pauli.ofXSupport superXData
def superXSupp : List (Fin N) := ancX :: superXData

-- Adjacent surviving healthy weight-6 Z-check Z(0, 8) (overlaps superX on {4, 144})
def adjZData : List (Fin N) :=
  [⟨4, by decide⟩, ⟨127, by decide⟩, ⟨139, by decide⟩,
   ⟨144, by decide⟩, ⟨149, by decide⟩, ⟨259, by decide⟩]

def adjZ : Pauli N := Pauli.ofZSupport adjZData

-- Dual weight-10 Z super-stabilizer Z(0, 3) ⊕ Z(1, 0) (overlaps superX on {144, 165, 254, 263})
def superZData : List (Fin N) :=
  [⟨20, by decide⟩, ⟨122, by decide⟩, ⟨131, by decide⟩, ⟨134, by decide⟩,
   ⟨144, by decide⟩, ⟨151, by decide⟩, ⟨160, by decide⟩, ⟨165, by decide⟩,
   ⟨254, by decide⟩, ⟨263, by decide⟩]

def superZ : Pauli N := Pauli.ofZSupport superZData
def superZSupp : List (Fin N) := ancZ :: superZData

-- Local L-block row-9 y-cycle axis containing {L(9,2)=109, L(9,7)=114}
def row9Axis : List (Fin N) := [sx_L2, sx_L3]

/-- NAIVE / BAD block-grouped weight-10 schedule (4 L qubits then 6 R qubits):
    midpoint faults create pure-L weight-4 and pure-R weight-5 hook errors! -/
def badSuperXSchedule : Circuit N :=
  xExtractSched ancX [sx_L0, sx_L1, sx_L2, sx_L3, sx_R0, sx_R1, sx_R2, sx_R3, sx_R4, sx_R5]

/-- CP-SAT L/R-interleaved GOOD weight-10 schedule:
    interleaves L and R across all 10 CNOTs (`R, L, R, L, R, L, R, R, L, R`), separating
    `sx_L2` and `sx_L3` and eliminating ALL pure-block hooks of weight ≥ 2! -/
def goodSuperXSchedule : Circuit N :=
  xExtractSched ancX [sx_R0, sx_L2, sx_R1, sx_L0, sx_R2, sx_L1, sx_R3, sx_R4, sx_L3, sx_R5]

/-- CP-SAT L/R-interleaved weight-10 Z super-stabilizer schedule on 289 qubits. -/
def goodSuperZSchedule : Circuit N :=
  zExtractSched ancZ [⟨144, by decide⟩, ⟨20, by decide⟩, ⟨151, by decide⟩, ⟨122, by decide⟩,
                      ⟨160, by decide⟩, ⟨131, by decide⟩, ⟨165, by decide⟩, ⟨254, by decide⟩,
                      ⟨134, by decide⟩, ⟨263, by decide⟩]

private theorem superX_outside (i : Fin N) (h : Pauli.memFin i superXSupp = false) :
    superX.xMask i = false ∧ superX.zMask i = false := by
  simp only [superXSupp, Pauli.memFin, Bool.or_eq_false_iff] at h
  exact Pauli.ofXSupport_outside superXData i h.2

private theorem superZ_outside (i : Fin N) (h : Pauli.memFin i superZSupp = false) :
    superZ.xMask i = false ∧ superZ.zMask i = false := by
  simp only [superZSupp, Pauli.memFin, Bool.or_eq_false_iff] at h
  exact Pauli.ofZSupport_outside superZData i h.2

/-- Exact 289-qubit super-stabilizer commutation: weight-10 `superX` commutes with BOTH
    the adjacent healthy weight-6 `adjZ` (overlap 2) AND the dual weight-10 `superZ` (overlap 4)! -/
theorem two_gross_dead1_super_commutes :
    Pauli.commutes superX adjZ = true ∧
    Pauli.commutes superX superZ = true := by
  constructor
  · rw [Pauli.commutes_eq_of_support superXData superX adjZ (by decide)]
    · decide
    · intro i hi
      rcases Pauli.ofXSupport_outside superXData i hi with ⟨hx, hz⟩
      simp [Pauli.sympBit, superX, hx, hz]
  · rw [Pauli.commutes_eq_of_support superXData superX superZ (by decide)]
    · decide
    · intro i hi
      rcases Pauli.ofXSupport_outside superXData i hi with ⟨hx, hz⟩
      simp [Pauli.sympBit, superX, hx, hz]

/-- Exact full-289-qubit stabilizer measurement verification for weight-10 `superX`
    (both BAD and GOOD schedules) and weight-10 `superZ`. -/
theorem two_gross_dead1_super_measures :
    measuresStabilizer ancX superX badSuperXSchedule = true ∧
    measuresStabilizer ancX superX goodSuperXSchedule = true ∧
    measuresStabilizer ancZ superZ goodSuperZSchedule = true := by
  refine ⟨?_, ?_, ?_⟩
  · exact measuresStabilizerOn_sound superXSupp ancX superX badSuperXSchedule
      (by decide) superX_outside (by decide) (by decide)
  · exact measuresStabilizerOn_sound superXSupp ancX superX goodSuperXSchedule
      (by decide) superX_outside (by decide) (by decide)
  · exact measuresStabilizerOn_sound superZSupp ancZ superZ goodSuperZSchedule
      (by decide) superZ_outside (by decide) (by decide)

/-- Exact hook-error separation on the 289-qubit Two-Gross Dead-1 weight-10 super-stabilizer:
    `badSuperXSchedule` FAILS both `pureBlockHookFreeOn` (maxPure=2) and `hookErrorFreeOn`,
    while `goodSuperXSchedule` PASSES both (even with maxPure=1: zero pure-block hooks of
    weight ≥ 2!) across all 39 fault injection sites! -/
theorem two_gross_dead1_super_hook_verified :
    pureBlockHookFreeOn superXData leftCut 2 [ancX] [Pauli.id N, superX] badSuperXSchedule = false ∧
    hookErrorFreeOn superXSupp row9Axis [ancX] [Pauli.id N, superX] badSuperXSchedule = false ∧
    pureBlockHookFreeOn superXData leftCut 1 [ancX] [Pauli.id N, superX] goodSuperXSchedule = true ∧
    hookErrorFreeOn superXSupp row9Axis [ancX] [Pauli.id N, superX] goodSuperXSchedule = true := by
  decide

end TwoGrossDead1Surgery287

end QuantumJIT
