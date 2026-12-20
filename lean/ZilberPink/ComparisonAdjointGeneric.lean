import ZilberPink.ComparisonLatticeTorus
import ZilberPink.ComparisonTensorPath
import ZilberPink.PointRealizationBaire

/-!
# Comparison at a jointly generic point

The nongeneric points lie in the union of countably many
proper special subvarieties. For a rational Hodge quotient
one jointly generic point suffices.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {B : ModelObj} {r s : ℕ}

theorem meagre_nonmaximal (V : Variation B.M r) :
    IsMeagre (B.M.value ⁻¹' {x | V.dimPointLie x ≠ V.data.g (whole B.X)}) := by
  letI := B.M.t1
  let S := {C ∈ V.data.special | C ≠ whole B.X}
  have hc : S.Countable := (V.countable_special_smooth B.smooth (V.closedTransported B.smooth)).mono
    (fun _ hx => hx.1)
  have hm : IsMeagre (⋃ C ∈ S, B.M.value ⁻¹' (C : Set B.X)) :=
    isMeagre_biUnion hc (fun C hC => ModelObj.meagre_of_proper hC.2)
  apply hm.mono
  intro y hy
  let x := B.M.value y
  obtain ⟨C,hC,hx,hg⟩ := V.exists_special_above B.smooth.1 (point x)
  obtain ⟨z,hz,he⟩ := (V.group_isGreatest (point x)).1
  have hz' : z = x := hz
  rw [hz'] at he
  have hn : C ≠ whole B.X := fun h => hy (he.trans (hg.symm.trans (congrArg V.data.g h)))
  exact mem_iUnion₂.mpr ⟨C,⟨hC,hn⟩,hx (mem_singleton x)⟩

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {z : X} {P : MTQuotient r s}

theorem LocalHodgeQuotient.of_joint_max (hs : M.Smooth) (hw : V.weight = W.weight)
    (hm : (V.directSum W hw).dimPointLie z = (V.directSum W hw).data.g (whole X))
    (hP : P.Compatible V.weight V.label (V.H z z) W.label (W.H z z)) :
    V.LocalHodgeQuotient W := by
  letI := M.pathConnected_points
  apply LocalHodgeQuotient.of_pointwise hs hw
  intro x
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  have hh : P.Compatible V.weight V.label (V.transportedFrame γ).val W.label (W.transportedFrame γ).val := by
    intro t ht
    have hu := V.joint_transported_torus W hw γ ht
    rw [(V.directSum W hw).genericGroup_eq_of_max hs hm] at hu
    have he := hP.intertwines_joint_group (V.polarized _ _ (V.covers z)).basis (W.polarized _ _ (W.covers z)).basis hu
    rwa [← hw] at he
  have hv : (MTQuotient.ofChange (V.transportChange γ)).Compatible V.weight V.label (V.H x x)
      V.label (V.transportedFrame γ).val :=
    (V.transportChange γ).torusMatch_mul _ _ (V.polarized _ _ (V.covers x)).basis
  have hu : (MTQuotient.ofChange (W.transportChange γ)⁻¹).Compatible V.weight W.label (W.transportedFrame γ).val
      W.label (W.H x x) :=
    ((W.transportChange γ).torusMatch_mul _ _ (W.polarized _ _ (W.covers x)).basis).inv
  exact ⟨_,hu.comp (hh.comp hv)⟩

end
end ZilberPink.Coordinates.Variation
