import ZilberPink.JointDominance
import ZilberPink.JointDominancePullback

/-!
# The kernel criterion after a finite source cover

On a fixed cover and a target map with Hodge lifts,
the exact condition for a linear comparison on loop
matrices is finite monodromy on the kernel of the target
map. The same condition is necessary for every
moving loop realization, without any dominance hypothesis.
-/

namespace ZilberPink.Coordinates.Variation

open Function Set ProjectiveModel
noncomputable section

variable {A B C : ModelObj} {r s : ℕ} {z : C.X}
    {f : C.X → A.X} {g : C.X → B.X}
    {hf : C.M.RegularInCharts A.M f} {hg : C.M.RegularInCharts B.M g}
    {V : Variation A.M r}

theorem LoopMap.pi {U : Variation C.M s} {W : Variation C.M r} {F : Mat s →ₗ[ℂ] Mat r}
    (h : U.LoopMap W z F) (t : C.M.Loops z) : F (U.piMatrices (C.M.point z) t) = W.piMatrices (C.M.point z) t := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective t.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = t at hγ
  subst t
  exact h γ

variable (D : V.MonodromySplit A.smooth (f z))

theorem MonodromySplit.finiteKernel_of_pullback_loopMap
    (he : (V.pullback hf).monodromySpace z = V.monodromySpace (f z)) {U : Variation B.M s} {F : Mat s →ₗ[ℂ] Mat D.s}
    (h : (U.pullback hg).LoopMap (D.moving.variation.pullback hf) z F) :
    (V.pullback hf).FiniteKernelImage hg z := by
  obtain ⟨E⟩ := (V.pullback hf).exists_monodromySplit_smooth C.smooth z
  obtain ⟨X,hi,hX⟩ := D.exists_pullback_loop_isomorphism E he
  refine (E.finite_on_normal_iff _).mpr fun t ht => ?_
  have h₁ : F 1 = 1 := by simpa only [map_one] using h.pi 1
  have hh : (D.moving.variation.pullback hf).piMatrices (C.M.point z) t = 1 := by
    rw [← h.pi,U.piMatrices_pullback]
    change F (U.piMatrices (B.M.point (g z)) (hg.loops z t)) = 1
    rw [show hg.loops z t = 1 from ht,map_one,h₁]
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨u,rfl⟩ := hi.2 v
  rw [Matrix.mulVec_mulVec,hX,hh,Matrix.mul_one,Matrix.one_mulVec]

theorem MonodromySplit.finiteKernel_iff_pullback_loopMap
    (he : (V.pullback hf).monodromySpace z = V.monodromySpace (f z)) (h : hg.HasHodgeLifts) :
    (V.pullback hf).FiniteKernelImage hg z ↔ ∃ (W : WeightedVariation B.M 0) (F : Mat W.r →ₗ[ℂ] Mat D.s),
      (W.V.pullback hg).LoopMap (D.moving.variation.pullback hf) z F := by
  refine ⟨fun hk => ?_,fun ⟨_,_,hw⟩ => D.finiteKernel_of_pullback_loopMap he hw⟩
  obtain ⟨E⟩ := (V.pullback hf).exists_monodromySplit_smooth C.smooth z
  obtain ⟨W,hw⟩ := h E hk
  exact ⟨W,(hw.trans (D.loopInclusion_pullback E he)).loopMap⟩

theorem MovingLoopRealization.finiteKernelImage (R : V.MovingLoopRealization A.smooth) :
    (V.pullback R.map).FiniteKernelImage R.regular R.z :=
  R.D.finiteKernel_of_pullback_loopMap (V.pullback_monodromySpace R.map R.covering R.fibers R.z) R.loops

theorem FiniteKernelImage.exists_realization_cover
    (h : (V.pullback hf).FiniteKernelImage hg z)
    (hc : IsCoveringMap hf.onPoints) (ho : Surjective f) (hh : ∀ x, (f ⁻¹' {x}).Finite)
    (hb : B.M.StableOverAlgebraics) (hl : hg.HasHodgeLifts) :
    ∃ R : V.MovingLoopRealization A.smooth, R.C = C ∧ R.B = B := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth A.smooth (f z)
  obtain ⟨W,F,hw⟩ := (E.finiteKernel_iff_pullback_loopMap (V.pullback_monodromySpace hf hc hh z) hl).mp h
  let R : V.MovingLoopRealization A.smooth := ⟨C,f,hf,hc,ho,hh,z,E,B,hb,W,g,hg,F,hw⟩
  exact ⟨R,rfl,rfl⟩

end
end ZilberPink.Coordinates.Variation
