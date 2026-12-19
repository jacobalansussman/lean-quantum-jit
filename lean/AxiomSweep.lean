import QuantumJIT
import Lean
open Lean Elab Command

/-!
  Axiom audit for the whole library.  Not part of the `QuantumJIT` build target; run it with

      cd lean && lake build && lake env lean AxiomSweep.lean

  It walks every theorem declared in a `QuantumJIT.*` module, collects the axioms each one
  depends on, and reports (a) any `axiom` declared by the project and (b) any theorem that
  uses an axiom other than `propext`, `Quot.sound` or `Classical.choice`.  A `sorry`
  shows up as `sorryAx` and `native_decide` as `Lean.ofReduceBool`, so both would be
  listed under "NON-STANDARD".  The last line must read
  `theorems with NON-STANDARD axioms: 0`.
-/

/-- Sweep every declaration defined in a QuantumJIT.* module and report axiom usage. -/
elab "#axiom_sweep" : command => do
  let env ← getEnv
  let mut total := 0
  let mut thms := 0
  let mut counts : Std.HashMap String Nat := {}
  let mut bad : Array (Name × Array Name) := #[]
  let mut perModule : Std.HashMap String (Nat × Nat × Nat × Nat) := {}  -- thms, zeroAx, usesChoice, other
  let std : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut declaredAxioms : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some modIdx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[modIdx.toNat]!
    unless (`QuantumJIT).isPrefixOf modName do continue
    if n.isInternal then continue
    total := total + 1
    if let .axiomInfo _ := ci then declaredAxioms := declaredAxioms.push n
    let isThm := match ci with | .thmInfo _ => true | _ => false
    unless isThm do continue
    thms := thms + 1
    let axs ← Lean.collectAxioms n
    let axsSorted := axs.qsort (fun a b => a.toString < b.toString)
    let key := toString axsSorted
    counts := counts.insert key (counts.getD key 0 + 1)
    let (t, z, c, o) := perModule.getD modName.toString (0,0,0,0)
    let isZero := axs.isEmpty
    let usesChoice := axs.contains ``Classical.choice
    let other := axs.any (fun a => !std.contains a)
    perModule := perModule.insert modName.toString (t+1, z + (if isZero then 1 else 0), c + (if usesChoice then 1 else 0), o + (if other then 1 else 0))
    if other then bad := bad.push (n, axs)
  logInfo m!"declarations (non-internal) in QuantumJIT.*: {total}; theorems: {thms}"
  logInfo m!"declared axioms in QuantumJIT.*: {declaredAxioms}"
  for (k, v) in counts.toList do
    logInfo m!"axiom set {k}: {v} theorems"
  for (k, (t,z,c,o)) in perModule.toList do
    logInfo m!"module {k}: theorems={t} zeroAxiom={z} usesClassicalChoice={c} nonStandardAxioms={o}"
  logInfo m!"theorems with NON-STANDARD axioms: {bad.size}"
  for (n, axs) in bad do
    logInfo m!"  {n}: {axs}"

#axiom_sweep
