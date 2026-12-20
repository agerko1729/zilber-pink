import ZilberPink.ComparisonInversePath
import ZilberPink.PeriodMovingCover
import ZilberPink.AffinePowerJoint

/-!
# Arithmetic comparison across isogenies of generic groups
-/

namespace ZilberPink.Coordinates

open Set IntegralImages
noncomputable section

variable {S : ModelObj} {r s : ℕ} {V : Variation S.M r} {W : Variation S.M s} {z : S.X}

theorem Variation.LocalHodgeRepresentation.heightComparison_iff (h : V.LocalHodgeRepresentation W)
    (hS : S.M.StableOverAlgebraics) (hd : V.data.g (whole S.X) = W.data.g (whole S.X)) :
    V.HasHeightComparison ↔ W.HasHeightComparison := by
  refine ⟨h.heightComparison S.smooth hS,fun hw => ?_⟩
  obtain ⟨z,d,hb⟩ := h.reverse_path_height hd
  obtain ⟨N,hN⟩ := W.exists_path_of_intrinsic_height S.smooth hS z
  obtain ⟨k,hk⟩ := hw.polynomial S.smooth
  apply V.hasHeightComparison_iff_marked_height.mpr
  refine ⟨z,(3+(N+k))*d,fun Z hZ => ?_⟩
  obtain ⟨x,hx,hv⟩ := (V.group_isGreatest Z).1
  have hu := W.group_of_max_orbit_smooth S.smooth hx (h.max_of_max S.smooth hx (V.orbit_of_max_group_smooth S.smooth hx hv))
  obtain ⟨γ,hγ⟩ := hN Z hZ x hx hu
  let t : V.GenericMark z Z := ⟨x,hx,hv,V.transportChange γ,V.transportChange_integral γ,V.transportChange_isometry γ⟩
  refine ⟨t,(hb x γ).trans ?_⟩
  let b := 2+S.M.chartCost Z
  have he : Tensor.pointBasisHeight W.weight W.label (W.transportedFrame γ).val ≤ b^(N+k) := by
    rw [pow_add]
    exact hγ.trans (Nat.mul_le_mul_left _ (hk Z hZ))
  have hg : 2 ≤ b := by unfold b;omega
  have hi : 1 ≤ b^(N+k) := one_le_pow₀ (by omega)
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  exact (show 2+Tensor.pointBasisHeight W.weight W.label (W.transportedFrame γ).val ≤ 3*b^(N+k) by omega).trans
    (mul_pow_le hg 3 _)

theorem Variation.FullMonodromyLie.group_dimension (h : V.FullMonodromyLie S.smooth z) (x : S.X) :
    V.data.g (whole S.X) = V.monodromyDimension x := by
  obtain ⟨y,_,hy⟩ := (V.group_isGreatest (whole S.X)).1
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth S.smooth z
  have he : lieSpace (V.rational_algebraicMonodromy y) = V.pointLieSpace y := by
    rw [h.at_point y]
    ext T
    change T ∈ lie (V.genericGroup y) ↔ T ∈ lie (V.markedGroup y y)
    rw [V.genericGroup_eq_of_max S.smooth hy]
  rw [←hy,D.rank_at x,← D.rank_at y,monodromyDimension,he]

theorem Variation.FullMonodromyLie.heightComparison_iff_moving (h : V.FullMonodromyLie S.smooth z)
    (hS : S.M.StableOverAlgebraics) (D : V.MonodromySplit S.smooth z) :
    V.HasHeightComparison ↔ D.moving.variation.HasHeightComparison := by
  apply (V.endSubsystem_representation S.smooth z D.moving).heightComparison_iff hS
  rw [h.group_dimension z,D.fullLie.group_dimension z,D.rank_at,D.moving_rank_at]

theorem Variation.LoopMap.heightComparison_of_full {F : Mat r →ₗ[ℂ] Mat s} (h : V.LoopMap W z F)
    (hS : S.M.StableOverAlgebraics) (hw : W.FullMonodromyLie S.smooth z) (hv : V.HasHeightComparison) :
    W.HasHeightComparison := by
  obtain ⟨D⟩ := W.exists_monodromySplit_smooth S.smooth z
  apply (hw.heightComparison_iff_moving hS D).mpr
  exact (V.representation_endomorphisms.trans (h.end_quotient D).representation).heightComparison S.smooth hS hv

end
end ZilberPink.Coordinates
