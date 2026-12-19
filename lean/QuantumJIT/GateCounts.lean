import QuantumJIT.Circuit
import QuantumJIT.Parametric
import QuantumJIT.Permuted

/-!
  QuantumJIT.GateCounts: machine-checked gate counts for the routing constructions.

  The equivalence theorems in `Circuit.lean`, `Parametric.lean` and `Permuted.lean` state that
  each routing construction implements the intended gate; the gate counts quoted next to them
  (`4(k-1)`, `4k-2`, `3k-2`, `3k-1` CNOTs for a `k`-hop path) previously appeared only in
  docstrings.  This module proves them as list-length theorems, with `k = mids.length + 1`
  (the number of couplers on the path `a :: mids ++ [c]`).

  These are counts of gates in the emitted list.  Nothing here is a statement about circuit
  depth or optimality: no depth function is defined in this library.
-/

namespace QuantumJIT

/-- A reversed CNOT V-ladder over `rm.length` intermediate qubits has `2·|rm| + 1` CNOTs. -/
theorem vLadderRev_length {n : Nat} (a : Fin n) (rm : List (Fin n)) (c : Fin n) :
    (vLadderRev a rm c).length = 2 * rm.length + 1 := by
  induction rm generalizing c with
  | nil => rfl
  | cons b rest ih => simp [vLadderRev, ih]; omega

/-- `linearBridge` over a non-empty list of intermediates uses exactly `4·|mids|` CNOTs,
    i.e. `4(k-1)` for a `k`-hop path. -/
theorem linearBridge_length {n : Nat} (a : Fin n) (mids : List (Fin n)) (c : Fin n)
    (hne : mids ≠ []) :
    (linearBridge a mids c).length = 4 * mids.length := by
  unfold linearBridge
  cases hrev : mids.reverse with
  | nil =>
    have : mids = [] := by simpa using hrev
    exact absurd this hne
  | cons b rest =>
    have hlen : mids.length = rest.length + 1 := by
      have := congrArg List.length hrev
      simpa using this
    simp [vLadderRev_length, hlen]
    omega

/-- Parametric V-ladder: `2·|rm| + 1` CNOTs. -/
theorem pvLadderRev_length {Angle : Type} {n : Nat} (a : Fin n) (rm : List (Fin n))
    (c : Fin n) :
    (pvLadderRev (Angle := Angle) a rm c).length = 2 * rm.length + 1 := by
  induction rm generalizing c with
  | nil => rfl
  | cons b rest ih => simp [pvLadderRev, ih]; omega

/-- The `ZZ(θ)` phase-gadget bridge has `4·|mids| + 3` gates: `4k - 2` CNOTs plus one `RZ`
    for a `k`-hop path. -/
theorem zzPhaseGadgetBridge_length {Angle : Type} {n : Nat} (a : Fin n)
    (mids : List (Fin n)) (c : Fin n) (θ : Angle) :
    (zzPhaseGadgetBridge a mids c θ).length = 4 * mids.length + 3 := by
  simp [zzPhaseGadgetBridge, pvLadderRev_length]; omega

/-- A path with `|mids| + 1` vertices has `|mids|` consecutive edges. -/
theorem swapPathEdges_length {n : Nat} (a : Fin n) (mids : List (Fin n)) :
    (swapPathEdges (a :: mids)).length = mids.length := by
  induction mids generalizing a with
  | nil => rfl
  | cons b rest ih => simp [swapPathEdges, ih]

/-- Each SWAP is emitted as three CNOTs. -/
theorem swapEdgesCX_length {Angle : Type} {n : Nat} (es : List (Fin n × Fin n)) :
    (swapEdgesCX (Angle := Angle) es).length = 3 * es.length := by
  induction es with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨a, b⟩; simp [swapEdgesCX, swapCX, ih]; omega

/-- One-way SWAP-chain routing of a CNOT: `3·|mids| + 1 = 3k - 2` CNOTs. -/
theorem onewayCX_length {Angle : Type} {n : Nat} (a : Fin n) (mids : List (Fin n))
    (c : Fin n) :
    (onewayCX (Angle := Angle) a mids c).length = 3 * mids.length + 1 := by
  simp [onewayCX, swapEdgesCX_length, swapPathEdges_length]

/-- One-way SWAP-chain routing of `ZZ(θ)`: `3·|mids| + 3` gates, i.e. `3k - 1` CNOTs plus
    one `RZ`. -/
theorem onewayZZ_length {Angle : Type} {n : Nat} (a : Fin n) (mids : List (Fin n))
    (c : Fin n) (θ : Angle) :
    (onewayZZ a mids c θ).length = 3 * mids.length + 3 := by
  simp [onewayZZ, swapEdgesCX_length, swapPathEdges_length]

/-- Two-sided ("meet-in-the-middle") SWAP-chain routing of a CNOT:
    `3·(|left| + |right|) + 1` CNOTs. -/
theorem mitmCX_length {Angle : Type} {n : Nat} (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n)) :
    (mitmCX (Angle := Angle) a leftMids c rightMids).length =
      3 * (leftMids.length + rightMids.length) + 1 := by
  simp [mitmCX, mitmSwapEdges, swapEdgesCX_length, swapPathEdges_length]

/-- Two-sided SWAP-chain routing of `ZZ(θ)`: `3·(|left| + |right|) + 3` gates. -/
theorem mitmZZ_length {Angle : Type} {n : Nat} (a : Fin n) (leftMids : List (Fin n))
    (c : Fin n) (rightMids : List (Fin n)) (θ : Angle) :
    (mitmZZ a leftMids c rightMids θ).length =
      3 * (leftMids.length + rightMids.length) + 3 := by
  simp [mitmZZ, mitmSwapEdges, swapEdgesCX_length, swapPathEdges_length]

end QuantumJIT
