import ZilberPink.PointExcessSets

/-!
# Relative point drops under an arithmetic isomorphism of bases
-/

namespace ZilberPink.Coordinates.PointExcess

open Set ModelObj
noncomputable section
variable {A B : ModelObj} (F : RegularIso A B) (hA : A.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics)
    (he : ∀ σ x, F.map (hA.act σ x) = hB.act σ (F.map x))
    {w : ℤ} (W : WeightedVariation A.M w) (Y : Subvariety A.X)

theorem iso_eq : WeightedVariation.pullback F.regular (WeightedVariation.pullback F.inverse W) = W :=
  WeightedVariation.pullback_eq_of_comp F.regular F.inverse A.M.regular_id W (funext F.map.symm_apply_apply)

theorem iso_period (hp : W.V.data.p Y = sdim Y) :
    (WeightedVariation.pullback F.inverse W).V.data.p (F.regular.imageClosure Y) = sdim (F.regular.imageClosure Y) := by
  let U := WeightedVariation.pullback F.inverse W
  have hu := U.V.pullback_period F.regular B.smooth Y
  change (WeightedVariation.pullback F.regular U).V.data.p Y = _ at hu
  rw [show WeightedVariation.pullback F.regular U = W from iso_eq F W] at hu
  exact hu.symm.trans (hp.trans (F.regular.sdim_imageClosure_eq_of_injOn Y F.map.injective.injOn).symm)

theorem iso_dense_of {arith : Prop} {k : ℤ} (hd : Dense arith W.V Y k)
    (heq : arith → ∃ (a : A.M.StableOverAlgebraics) (b : B.M.StableOverAlgebraics),
      ∀ σ x, F.map (a.act σ x) = b.act σ (F.map x)) :
    Dense arith (WeightedVariation.pullback F.inverse W).V (F.regular.imageClosure Y) k := by
  let U := WeightedVariation.pullback F.inverse W
  have hq : WeightedVariation.pullback F.regular U = W := iso_eq F W
  have hu := (U.V.pullback_ranks F.regular B.smooth Y).2
  change (WeightedVariation.pullback F.regular U).V.data.a Y = _ at hu
  rw [hq] at hu
  let T := drops arith U.V (F.regular.imageClosure Y) k
  have ht : drops arith W.V Y k ⊆ F.map ⁻¹' T := by
    rintro x ⟨hx,ha,hk⟩
    refine ⟨subset_closure ⟨x,hx,rfl⟩,fun h => ?_,?_⟩
    · obtain ⟨a,b,h'⟩ := heq h
      apply b.defined_of_mapsTo isClosed_singleton
      rintro σ _ rfl
      have hx' : a.act σ x = x := (a.image_eq_of_definedOverAlgebraics (ha h) σ).subset ⟨x,rfl,rfl⟩
      exact (h' σ x).symm.trans (congrArg F.map hx')
    have hi : U.V.pointOrbitRank (F.map x) = W.V.pointOrbitRank x :=
      (W.V.pullback_pointOrbitRank F.inverse _).trans (congrArg W.V.pointOrbitRank (F.map.symm_apply_apply x))
    rw [Variation.source_defect_sdim,← hu,F.regular.sdim_imageClosure_eq_of_injOn Y F.map.injective.injOn,hi]
    exact hk
  have hc : (Y : Set A.X) ⊆ F.map ⁻¹' closure T :=
    hd.trans (closure_minimal (ht.trans (preimage_mono subset_closure)) (isClosed_closure.preimage F.regular.continuous))
  exact closure_minimal (image_subset_iff.mpr hc) isClosed_closure

include he in
theorem iso_dense {arith : Prop} {k : ℤ} (hd : Dense arith W.V Y k) :
    Dense arith (WeightedVariation.pullback F.inverse W).V (F.regular.imageClosure Y) k :=
  iso_dense_of F W Y hd (fun _ => ⟨hA,hB,he⟩)

end
end ZilberPink.Coordinates.PointExcess
