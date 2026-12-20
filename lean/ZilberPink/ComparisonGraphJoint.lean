import ZilberPink.ComparisonGraphLocal
import ZilberPink.ComparisonGraphGroup
import ZilberPink.ComparisonTransportHeight

/-!
# One jointly generic fiber suffices in equal weight
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum
noncomputable section

variable {S : ModelObj} {r s : ℕ} {V : Variation S.M r} {W : Variation S.M s}
    (hw : V.weight = W.weight) {z : S.X}

theorem LocalHodgeRepresentation.of_joint_max
    (hm : (V.directSum W hw).dimPointLie z = (V.directSum W hw).data.g (whole S.X))
    (h : V.RepresentsAt W z) : V.LocalHodgeRepresentation W := by
  let U := V.directSum W hw
  obtain ⟨φ,hi,hj,hφ,ht⟩ := h
  have hz : z ∈ (whole S.X : Set S.X) := mem_univ _
  have hv := V.group_of_max_orbit_smooth S.smooth hz
    ((V.directSum_quotient_left W hw).max_of_max S.smooth hz (U.orbit_of_max_group_smooth S.smooth hz hm))
  have hr : RegularHom (V.genericGroup z) φ := by rwa [V.genericGroup_eq_of_max S.smooth hv]
  let H := RegularHom.blockGraph (V.markedGroup z z) φ
  have hg := V.markedGroup_rational hi
  have ha : U.markedGroup z z ⊆ H := by
    apply pointGroup_le _ _ _ (hφ.rational_blockGraph hg)
    rintro T ⟨b,hb,he⟩
    rw [(torusOperator_iff _ _ _ (U.polarized z z (U.covers z)).basis b T).mpr he]
    change torusOperator V.weight (Fin.append V.label W.label) (block (V.H z z) (W.H z z)) b ∈ H
    rw [torus_block _ _ _ (V.polarized _ _ hi).basis (W.polarized _ _ hj).basis]
    have he' := ht b hb
    rw [← hw] at he'
    rw [← he']
    exact hφ.mem_blockGraph hg (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ (V.polarized _ _ hi).basis hb))
  refine of_transported S.smooth hr fun x γ b hb => ?_
  have he := V.joint_transported_torus W hw γ hb
  rw [(V.directSum W hw).genericGroup_eq_of_max S.smooth hm] at he
  exact hφ.of_mem_blockGraph hg (torus_invertible _ _ _ (V.transportedFrame γ).property
    (torusOperator_mem _ _ _ (V.transportedFrame γ).property hb)) (ha he)

theorem localHodgeRepresentation_iff_joint_max
    (hm : (V.directSum W hw).dimPointLie z = (V.directSum W hw).data.g (whole S.X)) :
    V.LocalHodgeRepresentation W ↔ V.RepresentsAt W z :=
  ⟨fun h => h.representsAt z,LocalHodgeRepresentation.of_joint_max hw hm⟩

end
end ZilberPink.Coordinates.Variation
