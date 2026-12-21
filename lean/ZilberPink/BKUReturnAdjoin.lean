import ZilberPink.BKUReturnSpecials
import ZilberPink.AAJRank
import ZilberPink.ENPeriod

/-!
# Moving to weight zero in a list

Taking the endomorphisms of each term preserves the joint
orbit rank, including the dependencies between summands.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation MovingField
noncomputable section
variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {w : ℤ}

theorem Origin.adjoint {U : WeightedVariation B.M w} (h : Origin hb U) : Origin hb (MovingField.adjoint U) := by
  obtain ⟨A,ha,V,hp,hd,f,hf,he,rfl⟩ := h
  refine ⟨A,ha,MovingField.adjoint V,?_,?_,f,hf,he,rfl⟩
  · exact (V.V.endomorphisms_orbit _).trans_le (hp.trans_eq (V.V.endomorphisms_period _).symm)
  exact (V.V.endomorphisms_orbit _).trans_le hd

theorem adjoint_list (L : List (WeightedVariation B.M w)) :
    (sum L).V.LocalHodgeRepresentation (sum (L.map adjoint)).V ∧
      ∀ x, (sum L).V.pointOrbitRank x = (sum (L.map adjoint)).V.pointOrbitRank x := by
  induction L with
  | nil =>
    have hh (v : ℤ) (x : B.X) : (empty B.M v).V.pointOrbitRank x = 0 := by
      apply Filtered.rank_eq_zero_of_le
      intro T _
      rw [Subsingleton.elim (α := Mat 0) T 0]
      exact Submodule.zero_mem _
    exact ⟨representation_empty _ _, fun x => (hh w x).trans (hh 0 x).symm⟩
  | cons U L ih =>
    have hh : U.V.LocalHodgeRepresentation (adjoint U).V := U.V.representation_endomorphisms
    exact ⟨representation_plus hh ih.1, fun x => point_rank_plus_of_representation hh ih.1 x
      (U.V.endomorphisms_pointOrbitRank x).symm (ih.2 x)⟩

theorem domain_adjoint_list (L : List (WeightedVariation B.M w)) (Y : Subvariety B.X) :
    (sum L).V.data.a Y = (sum (L.map adjoint)).V.data.a Y := by
  simpa only [add_zero] using Variation.orbit_shift_of_points (c := 0)
    (fun x => sub_eq_zero.mpr ((adjoint_list L).2 x)) Y

theorem joint_adjoint_iff (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w)) :
    B.ArithmeticJointFinite (sum L) ↔ B.ArithmeticJointFinite (sum (L.map adjoint)) :=
  B.arithmeticJointFinite_iff_of_point_rank hb _ _ (adjoint_list L).1 (adjoint_list L).2

end
end ZilberPink.Coordinates.RankOneProducts
