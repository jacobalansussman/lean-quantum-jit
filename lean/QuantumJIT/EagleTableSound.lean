import QuantumJIT.Parametric
import QuantumJIT.GeneratedCert
import QuantumJIT.DemoFast127
import QuantumJIT.DemoPermuted127
import QuantumJIT.EndToEndApprox
import QuantumJIT.DynamicalDecoupling

/-!
  QuantumJIT.EagleTableSound: discharging the `PackedAdj.SoundFor` hypothesis.

  `hardwareValidFast_sound` (Parametric.lean) lifts a packed-table check to the explicit
  edge-list specification `pHardwareValid liveEdges`, but only under the hypothesis
  `PackedAdj.SoundFor buckets liveEdges`.  The packed tables used by the 127-qubit demos are
  16 opaque hex literals produced by an untrusted Python packer, so without this file the
  demos only certify "every two-qubit gate is in the packed table", not "every two-qubit gate
  is on a live coupler".

  This module proves, by kernel evaluation over all `127 × 127` qubit pairs, that the packed
  table reports an edge only if it is in the explicit 143-edge list
  `GeneratedCert.liveCouplers` (soundness) and reports every edge in that list (completeness).
  That list equals the 144-edge heavy-hex coupling map of the 127-qubit IBM Eagle device
  `ibm_sherbrooke` with coupler `(19, 20)` removed; the match against the device data is
  checked outside Lean (see `sim/check_eagle_edge_list.py`).

  The table proof is a one-time cost per calibration snapshot (seconds); per-circuit
  certificates then reuse it via `hardwareValidFast_sound`.
-/

namespace QuantumJIT.EagleTableSound

open QuantumJIT

/-- The three demo modules carry literally the same packed table. -/
theorem demoPermuted_table_eq :
    DemoPermuted127.liveEagle143Packed = DemoFast127.liveEagle143Packed := by decide

theorem e2e_table_eq :
    EndToEndApprox.liveEagle143Packed = DemoFast127.liveEagle143Packed := by decide

/-- Soundness of the packed Eagle table: every pair it reports as coupled is one of the
    143 explicitly listed live couplers. -/
theorem eagle_packed_sound :
    PackedAdj.SoundFor (n := 127) DemoFast127.liveEagle143Packed
      GeneratedCert.liveCouplers := by
  unfold PackedAdj.SoundFor
  decide +kernel

/-- Completeness of the packed Eagle table: every listed live coupler is reported, in both
    orientations. -/
theorem eagle_packed_complete :
    GeneratedCert.liveCouplers.all (fun e =>
      PackedAdj.hasEdge DemoFast127.liveEagle143Packed e.1.val e.2.val &&
      PackedAdj.hasEdge DemoFast127.liveEagle143Packed e.2.val e.1.val) = true := by
  decide +kernel

/-- The explicit list has exactly 143 entries. -/
theorem liveCouplers_length : GeneratedCert.liveCouplers.length = 143 := by decide +kernel

/-- `DemoFast127`: the re-synthesized circuit obeys the explicit 143-edge specification. -/
theorem demoFast_valid_vs_edge_list (M : PhaseModel) (θ₁ θ₂ α β : M.Angle) :
    pHardwareValid GeneratedCert.liveCouplers
      (DemoFast127.resynthCircuit127 M θ₁ θ₂ α β) = true :=
  hardwareValidFast_sound _ _ eagle_packed_sound _
    (DemoFast127.resynth_passes_drifted_eagle_143 M θ₁ θ₂ α β)

/-- `DemoPermuted127`: the routed circuit obeys the explicit 143-edge specification. -/
theorem demoPermuted_valid_vs_edge_list (M : PhaseModel) (θ₁ θ₂ α β : M.Angle) :
    pHardwareValid GeneratedCert.liveCouplers
      (DemoPermuted127.resynthCircuit127 M θ₁ θ₂ α β) = true :=
  hardwareValidFast_sound _ _ (demoPermuted_table_eq ▸ eagle_packed_sound) _
    (DemoPermuted127.resynth_passes_drifted_eagle_143 M θ₁ θ₂ α β)

/-- `EndToEndApprox`: the routed 127-qubit circuit obeys the explicit 143-edge specification. -/
theorem e2e_valid_vs_edge_list (M : PhaseModel) (θ_ising θ_qft32 : M.Angle) :
    pHardwareValid GeneratedCert.liveCouplers
      (EndToEndApprox.routed127 M θ_ising θ_qft32) = true :=
  hardwareValidFast_sound _ _ (e2e_table_eq ▸ eagle_packed_sound) _
    (EndToEndApprox.hardware127_valid M θ_ising θ_qft32)

/-- Every coupler used by the `DynamicalDecoupling` 127-qubit demo
    (`eagleLiveCouplers127`) is one of the 143 live Eagle couplers, in one orientation or
    the other. -/
theorem dd_demo_couplers_are_eagle :
    DynamicalDecoupling.eagleLiveCouplers127.all (fun e =>
      GeneratedCert.liveCouplers.any (fun l =>
        (l.1.val == e.1.val && l.2.val == e.2.val) ||
        (l.1.val == e.2.val && l.2.val == e.1.val))) = true := by
  decide +kernel

end QuantumJIT.EagleTableSound
