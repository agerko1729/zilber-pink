import ZilberPink.TransvectionBlock
import ZilberPink.TransvectionLoops
import ZilberPink.NFMonodromy
import ZilberPink.FFAxes

/-!
# The generic derived algebra of a direct sum acts with trace zero on each block
-/

namespace ZilberPink.Coordinates.Variation

open HodgeSum Transvection
variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (hw : V.weight = W.weight) (z : X)

theorem directSum_weilForm :
    weilForm (V.directSum W hw).weight (V.directSum W hw).label ((V.directSum W hw).Q z) ((V.directSum W hw).H z z) =
      block (weilForm V.weight V.label (V.Q z) (V.H z z)) (weilForm W.weight W.label (W.Q z) (W.H z z)) := by
  change weilForm V.weight (Fin.append V.label W.label) (block (V.Q z) (W.Q z)) (block (V.H z z) (W.H z z)) = _
  rw [weilForm,block_map,transpose_blocks,torus_block _ _ _ (V.polarized z z (V.covers z)).basis
    (W.polarized z z (W.covers z)).basis,block_mul,← hw]
  rfl

variable [IrreducibleSpace X] (hs : M.Smooth)

include hs in
theorem directSum_generic_lie_block {T : Mat (r+s)} (ht : T ∈ lie ((V.directSum W hw).genericGroup z)) :
    ∃ (A : Mat r) (B : Mat s), T = block A B := by
  let U := V.directSum W hw
  letI := M.pathConnected_points
  obtain ⟨x,_,hm⟩ := (U.group_isGreatest (whole X)).1
  let γ := PathConnectedSpace.somePath (M.point z) (M.point x)
  let e := U.transportChange γ
  have h : e.act T ∈ lie (U.genericGroup x) := e.maps_lie (U.transport_maps_genericGroup γ) ht
  rw [U.genericGroup_eq_of_max hs hm] at h
  let A := (projLeft r s).l (e.act T)
  let B := (projRight r s).l (e.act T)
  have he : e.act T = block A B := V.directSum_lie_block W hw x h
  refine ⟨(V.transportChange γ.symm).l * A * (V.transportChange γ).l,
    (W.transportChange γ.symm).l * B * (W.transportChange γ).l,?_⟩
  conv_lhs => rw [← e.reverse_act T,he]
  change (U.transportChange γ).v * block A B * (U.transportChange γ).l = _
  rw [← U.transportChange_symm_l,V.directSum_transport,V.directSum_transport,block_mul,block_mul]

include hs in
theorem directSum_derived_le :
    derivedSpan ((V.directSum W hw).genericGroup z) ≤ traceBlocks r s := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨A,ha,B,hb,rfl⟩
  obtain ⟨P,Q,rfl⟩ := V.directSum_generic_lie_block W hw z hs ha
  obtain ⟨R,S,rfl⟩ := V.directSum_generic_lie_block W hw z hs hb
  rw [block_mul,block_mul,block_sub]
  exact mem_traceBlocks.mpr ⟨bracket_traceless _ _,bracket_traceless _ _⟩

end ZilberPink.Coordinates.Variation
