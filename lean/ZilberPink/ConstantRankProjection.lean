import ZilberPink.ConstantRankLeaves

/-!
# The constant rank theorem with a prescribed projection of the image
-/

namespace ZilberPink.ConstantRank

open Function Set Filter
open scoped Topology
noncomputable section

open Module
variable {E F A B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    {f : E → F} {g : E → A} {x : E}

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ A] in
theorem rank_eq_ker (L : E →L[ℂ] F) (M : E →L[ℂ] A)
    (h : L.toLinearMap.ker = M.toLinearMap.ker) :
    finrank ℂ L.toLinearMap.range = finrank ℂ M.toLinearMap.range := by
  have hu := L.toLinearMap.finrank_range_add_finrank_ker
  have hv := M.toLinearMap.finrank_range_add_finrank_ker
  rw [h] at hu
  omega

/-- A prescribed projection that is a submersion at the center and
loses no tangent images nearby gives analytic coordinates on the image. -/
theorem prescribed (hf : AnalyticAt ℂ f x) (P : F →L[ℂ] A) (hs : Surjective (P.comp (fderiv ℂ f x)))
    (hk : ∀ᶠ t in 𝓝 x, (P.comp (fderiv ℂ f t)).toLinearMap.ker = (fderiv ℂ f t).toLinearMap.ker) :
    ∃ s : A → E, AnalyticAt ℂ s (P (f x)) ∧ s (P (f x)) = x ∧
      (∀ᶠ a in 𝓝 (P (f x)), P (f (s a)) = a) ∧ f =ᶠ[𝓝 x] fun y => f (s (P (f y))) := by
  haveI := FiniteDimensional.complete ℂ F
  haveI := FiniteDimensional.complete ℂ A
  haveI := FiniteDimensional.complete ℂ E
  let U := (fderiv ℂ f x).toLinearMap.range
  haveI := FiniteDimensional.complete ℂ (fderiv ℂ f x).toLinearMap.range
  have hd : finrank ℂ U = finrank ℂ A := by
    have hr := (rank_eq_ker _ _ hk.self_of_nhds).symm
    rw [LinearMap.range_eq_top.mpr hs,finrank_top] at hr
    exact hr
  have hr : ∀ᶠ t in 𝓝 x, finrank ℂ (fderiv ℂ f t).toLinearMap.range ≤ finrank ℂ U := by
    filter_upwards [hk] with t ht
    exact (rank_eq_ker _ _ ht).ge.trans ((Submodule.finrank_le _).trans hd.ge)
  obtain ⟨Q,g,hg,h₀,_,hh⟩ := exists_slice hf hr
  let L := P ∘ f ∘ g
  let t := Q (f x)
  have ha : AnalyticAt ℂ L t := (P.analyticAt _).comp (hf.comp_of_eq hg h₀)
  have he : L t = P (f x) := congrArg (fun z => P (f z)) h₀
  have hi : L ∘ Q ∘ f =ᶠ[𝓝 x] P ∘ f := hh.mono fun _ hy => congrArg P hy.symm
  have hc := (ha.differentiableAt.hasFDerivAt.comp x
    (Q.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt)).congr_of_eventuallyEq hi.symm
  have hu := hc.unique (P.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt)
  have hL : Surjective (fderiv ℂ L t).toLinearMap := by
    intro z
    obtain ⟨v,hv⟩ := hs z
    exact ⟨Q (fderiv ℂ f x v),(DFunLike.congr_fun hu v).trans hv⟩
  let e := (LinearEquiv.ofBijective (fderiv ℂ L t).toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hL,hL⟩).toContinuousLinearEquiv
  have hD : HasStrictFDerivAt L e.toContinuousLinearMap t := ha.hasStrictFDerivAt
  let R := hD.localInverse L e t
  have hR : AnalyticAt ℂ R (L t) :=
    (hD.toOpenPartialHomeomorph L).analyticAt_symm' hD.mem_toOpenPartialHomeomorph_source ha hD.hasFDerivAt.fderiv
  have hx : R (L t) = t := hD.localInverse_apply_image
  refine ⟨g ∘ R,he ▸ hg.comp_of_eq hR hx,he ▸ (congrArg g hx).trans h₀,he ▸ hD.eventually_right_inverse,?_⟩
  filter_upwards [hh,hi,((Q.analyticAt _).comp hf).continuousAt.eventually hD.eventually_left_inverse]
    with y hy h₁ h₂
  change L (Q (f y)) = P (f y) at h₁
  change R (L (Q (f y))) = Q (f y) at h₂
  simpa only [comp_apply,← h₁,h₂] using hy
end
end ZilberPink.ConstantRank
