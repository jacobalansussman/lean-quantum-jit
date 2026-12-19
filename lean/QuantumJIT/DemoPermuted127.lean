import QuantumJIT.Permuted

/-!
  # Tracking a gate through a change of layout

  A logical CNOT on wires 19 and 20 becomes a physical CNOT on wires 2 and 3.
  The preceding ZZ rotation explains why. The direct coupler is disabled,
  so the router moves each state five hops along a different path. The two
  paths end on adjacent wires, where both interactions can run.

  Follow the change of layout through the definitions below.
  * `origChunk1` and `origChunk2` describe the rotation and the subsequent CNOT.
  * `resChunk1` implements the rotation with ten SWAPs and a two-CNOT gadget.
    The swaps cost three CNOTs each, for a total of 32 before simplification.
  * `σ1` records the resulting layout. Applying it to the next logical gate
    gives the CNOT on wires 2 and 3 in `resChunk2`. No return swaps are needed.
  * A one-way route and a fused SWAP and CNOT produce the final map `σFinal`.
    The last two chunks combine rotations and replace H–CX–H with CZ.

  `resynth_equiv_perm_127` proves equivalence up to `σFinal` on every input.
  The proof holds for angles in any model satisfying the `PhaseModel` laws.
  The concrete instance in `QuantumJIT.Parametric` has eight phase values.

  `resynth_passes_drifted_eagle_143` checks the two-qubit gates against a packed
  table. `QuantumJIT.EagleTableSound` connects that table to the 143-edge list.
-/

namespace QuantumJIT.DemoPermuted127

abbrev N : Nat := 127
abbrev q (k : Nat) : Fin N := Fin.ofNat' N k

/-- Packed adjacency table for the Eagle example.
    Removing the edge between wires 19 and 20 leaves 143 couplers. -/
def liveEagle143Packed : PackedAdj :=
[
  0xffff0806ffff0705ffff0604ff0f0503ffff0402ffff0301ffff0200ffff0e01, 0xffff1604ffff1200ffffff0cff110d0bffff0c0affff0b09ffff0a08ff100907,
  0xffff1816ff17150fffff1614ffff2115ffffff12ffff130effff1e0cffff1a08, 0xffff201eff1f1d11ffff1e1cff231d1bffff1c1aff1b1910ffff1a18ff221917,
  0xff282621ffff2725ffff3426ffff3320ffff2f1cffff2b18ffff2714ffff241f, 0xff302e23ffff2f2dff362e2cffff2d2bff2c2a22ffff2b29ff352a28ffff2927,
  0xffff4431ffff402dffff3c29ffff3825ffff3224ffff3331ff373230ffff312f, 0xffff403eff483f3dffff3e3cff3d3b35ffff3c3aff473b39ffff3a38ffff3934,
  0xffff4d3affff4a45ffff4644ff454337ffff4442ff494341ffff4240ff413f36, 0xff5b504effff4f4dff4e4c47ffff4d4bffff5a4cffff5946ffff5542ffff513e,
  0xff5d5856ffff5755ff565449ffff5553ff5c5452ffff5351ff525048ffff514f, 0xffff605effff5f5affff6a57ffff6653ffff624fffff5e4bffff584affff5957,
  0xffff6866ff67655cffff6664ff6e6563ffff6462ff63615bffff6260ff6d615f, 0xffff7a68ffff7664ffff7260ffff706bffff6c6aff6b695dffff6a68ff6f6967,
  0xffff7876ff77756effff7674ffff7573ffff7472ff73716dffffff72ffff7e6c, 0xffffffffffff7d70ffff7e7cffff7d7bffff7c7aff7b796fffff7a78ffff7977
]

-- Logical circuit chunks
noncomputable abbrev origChunk0 (M : PhaseModel) : PCircuit M.Angle N :=
  [PGate.H (q 0), PGate.CX (q 0) (q 14), PGate.CX (q 14) (q 18)]

/-- A ZZ rotation on logical wires 19 and 20. -/
noncomputable abbrev origChunk1 (M : PhaseModel) (θ₂ : M.Angle) : PCircuit M.Angle N :=
  [PGate.CX (q 19) (q 20), PGate.RZ (q 20) θ₂, PGate.CX (q 19) (q 20)]

/-- The same logical pair interacts again immediately after the rotation. -/
noncomputable abbrev origChunk2 (M : PhaseModel) : PCircuit M.Angle N :=
  [PGate.CX (q 19) (q 20)]

/-- A ZZ rotation between wires 60 and 62 via wire 61. -/
noncomputable abbrev origChunk3 (M : PhaseModel) (θ₁ : M.Angle) : PCircuit M.Angle N :=
  [PGate.CX (q 60) (q 62), PGate.RZ (q 62) θ₁, PGate.CX (q 60) (q 62)]

/-- The router combines this CNOT with a SWAP using two CNOTs. -/
noncomputable abbrev origChunk4 (M : PhaseModel) : PCircuit M.Angle N :=
  [PGate.CX (q 80) (q 81)]

/-- Rotations on the control commute with the CNOT and combine into one rotation. -/
noncomputable abbrev origChunk5 (M : PhaseModel) (α β : M.Angle) : PCircuit M.Angle N :=
  [PGate.RZ (q 44) α, PGate.CX (q 44) (q 45), PGate.RZ (q 44) β]

/-- Hadamards on the target turn a CNOT into CZ. -/
noncomputable abbrev origChunk6 (M : PhaseModel) : PCircuit M.Angle N :=
  [PGate.H (q 126), PGate.CX (q 112) (q 126), PGate.H (q 126)]

-- Meet-in-the-middle path halves for dead coupler `(19, 20)`
abbrev leftMids19 : List (Fin N) := [q 18, q 14, q 0, q 1, q 2]
abbrev rightMids20 : List (Fin N) := [q 21, q 22, q 15, q 4, q 3]

/-- Tracked exact permutations at each stage of compilation. -/
def σ1 : QPerm N := QPerm.ofSwaps (mitmSwapEdges (q 19) leftMids19 (q 20) rightMids20)
def σ2 : QPerm N := QPerm.comp (QPerm.ofSwaps (swapPathEdges [q 60, q 61])) σ1
def σFinal : QPerm N := QPerm.comp (QPerm.swap (q 80) (q 81)) σ2

-- Routed physical chunks
noncomputable abbrev resChunk1 (M : PhaseModel) (θ₂ : M.Angle) : PCircuit M.Angle N :=
  mitmZZ (q 19) leftMids19 (q 20) rightMids20 θ₂

noncomputable abbrev resChunk2 (M : PhaseModel) : PCircuit M.Angle N :=
  [PGate.CX (q 2) (q 3)]

noncomputable abbrev resChunk3 (M : PhaseModel) (θ₁ : M.Angle) : PCircuit M.Angle N :=
  onewayZZ (q 60) [q 61] (q 62) θ₁

noncomputable abbrev resChunk4 (M : PhaseModel) : PCircuit M.Angle N :=
  [PGate.CX (q 81) (q 80), PGate.CX (q 80) (q 81)]

noncomputable abbrev resChunk5 (M : PhaseModel) (α β : M.Angle) : PCircuit M.Angle N :=
  [PGate.RZ (q 44) (M.addAngle α β), PGate.CX (q 44) (q 45)]

noncomputable abbrev resChunk6 (M : PhaseModel) : PCircuit M.Angle N :=
  [PGate.CZ (q 112) (q 126)]

noncomputable abbrev origCircuit127 (M : PhaseModel) (θ₁ θ₂ α β : M.Angle) : PCircuit M.Angle N :=
  origChunk0 M ++ origChunk1 M θ₂ ++ origChunk2 M ++ origChunk3 M θ₁ ++
  origChunk4 M ++ origChunk5 M α β ++ origChunk6 M

noncomputable abbrev resynthCircuit127 (M : PhaseModel) (θ₁ θ₂ α β : M.Angle) : PCircuit M.Angle N :=
  origChunk0 M ++ resChunk1 M θ₂ ++ resChunk2 M ++ resChunk3 M θ₁ ++
  resChunk4 M ++ resChunk5 M α β ++ resChunk6 M

/-- The original circuit requires a connection absent from the supplied table. -/
theorem orig_fails_drifted_eagle_143 (M : PhaseModel) (θ₁ θ₂ α β : M.Angle) :
    hardwareValidFast liveEagle143Packed (origCircuit127 M θ₁ θ₂ α β) = false :=
  hardwareValidFast_append_false_l <|
  hardwareValidFast_append_false_l <|
  hardwareValidFast_append_false_l <|
  hardwareValidFast_append_false_l <|
  hardwareValidFast_append_false_l <|
  hardwareValidFast_append_false_r <|
  hardwareValidFast_cons_false rfl

/-- Every two-qubit gate in the routed circuit uses a listed connection.
    The adjacency check is independent of the rotation angles. -/
theorem resynth_passes_drifted_eagle_143 (M : PhaseModel) (θ₁ θ₂ α β : M.Angle) :
    hardwareValidFast liveEagle143Packed (resynthCircuit127 M θ₁ θ₂ α β) = true :=
  hardwareValidFast_append_true
    (hardwareValidFast_append_true
      (hardwareValidFast_append_true
        (hardwareValidFast_append_true
          (hardwareValidFast_append_true
            (hardwareValidFast_append_true
              (hardwareValidFast_cons_true rfl
                (hardwareValidFast_cons_true rfl
                  (hardwareValidFast_cons_true rfl rfl)))
              (hardwareValidFast_mitmZZ liveEagle143Packed
                (q 19) leftMids19 (q 20) rightMids20 θ₂ rfl rfl))
            (hardwareValidFast_cons_true rfl rfl))
          (hardwareValidFast_onewayZZ liveEagle143Packed
            (q 60) [q 61] (q 62) θ₁ rfl rfl))
        (hardwareValidFast_cons_true rfl (hardwareValidFast_cons_true rfl rfl)))
      (hardwareValidFast_cons_true rfl (hardwareValidFast_cons_true rfl rfl)))
    (hardwareValidFast_cons_true rfl rfl)

/-- The routed circuit agrees with the original after relabeling the outputs by `σFinal`.
    The proof composes local equivalences in execution order. At step 2,
    `perm_append_gate` applies the current layout to the next logical CNOT.
    This checks that the emitted gate uses the intended pair of states,
    even though both have moved since the start of the circuit. -/
theorem resynth_equiv_perm_127 (M : PhaseModel) (θ₁ θ₂ α β : M.Angle) :
    PCircuitEquivPerm M (origCircuit127 M θ₁ θ₂ α β) (resynthCircuit127 M θ₁ θ₂ α β) σFinal := by
  -- Step 0 leaves the prefix and input layout unchanged.
  have h0 : PCircuitEquivPerm M (origChunk0 M) (origChunk0 M) (QPerm.id N) :=
    perm_refl M (origChunk0 M)
  -- Step 1 routes the ZZ rotation and records the new layout in σ1.
  have h1' : PCircuitEquivPerm M (origChunk0 M ++ origChunk1 M θ₂)
      (origChunk0 M ++ resChunk1 M θ₂) σ1 :=
    perm_compose_id_left h0
      (perm_mitm_zz_route M (q 19) leftMids19 (q 20) rightMids20 θ₂ rfl rfl rfl)
  -- Step 2 maps the logical CNOT on (19, 20) to the physical pair (2, 3).
  have h2 : PCircuitEquivPerm M (origChunk0 M ++ origChunk1 M θ₂ ++ origChunk2 M)
      (origChunk0 M ++ resChunk1 M θ₂ ++ resChunk2 M) σ1 :=
    perm_append_gate h1' (PGate.CX (q 19) (q 20))
  -- Step 3 adds the one-way route on (60, 62) and updates the layout to σ2.
  have h3 : PCircuitEquivPerm M
      (origChunk0 M ++ origChunk1 M θ₂ ++ origChunk2 M ++ origChunk3 M θ₁)
      (origChunk0 M ++ resChunk1 M θ₂ ++ resChunk2 M ++ resChunk3 M θ₁) σ2 :=
    perm_compose h2 (perm_oneway_zz_route M (q 60) [q 61] (q 62) θ₁ rfl)
  -- Step 4 combines the SWAP and CNOT on (80, 81), yielding σFinal.
  have h4 : PCircuitEquivPerm M
      (origChunk0 M ++ origChunk1 M θ₂ ++ origChunk2 M ++ origChunk3 M θ₁ ++ origChunk4 M)
      (origChunk0 M ++ resChunk1 M θ₂ ++ resChunk2 M ++ resChunk3 M θ₁ ++ resChunk4 M) σFinal :=
    perm_emit_swap_and_cx_2cx_at h3 (q 80) (q 81) (q 80) (q 81) rfl rfl (ne_of_beq_false rfl)
  -- Step 5 combines two control rotations on wire 44.
  have h5 : PCircuitEquivPerm M
      (origChunk0 M ++ origChunk1 M θ₂ ++ origChunk2 M ++ origChunk3 M θ₁ ++ origChunk4 M ++ origChunk5 M α β)
      (origChunk0 M ++ resChunk1 M θ₂ ++ resChunk2 M ++ resChunk3 M θ₁ ++ resChunk4 M ++ resChunk5 M α β) σFinal :=
    perm_append_equiv h4 (PCircuitEquiv.trans
      (PCircuitEquiv.append (PCircuitEquiv.refl M [PGate.RZ (q 44) α])
        (cx_rz_ctrl_commute M (q 44) (q 45) β))
      (PCircuitEquiv.append (rz_add M (q 44) α β)
        (PCircuitEquiv.refl M [PGate.CX (q 44) (q 45)])))
  -- Step 6 replaces H–CX–H with CZ on (112, 126).
  exact perm_append_equiv h5 (p_cx_h_conjugate_cz M (q 112) (q 126) (ne_of_beq_false rfl))

end QuantumJIT.DemoPermuted127
