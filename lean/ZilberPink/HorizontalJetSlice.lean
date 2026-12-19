import ZilberPink.ABJSection

/-!
# A transverse slice preserving all local values

For a map of locally maximal rank, fix auxiliary parameters
whose differential is onto along the central fiber. There
is a holomorphic choice of a point on the slice through
the center with the same value of the original map.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module
open scoped Topology

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    {f : E → F} {p : E → H}

theorem exists_transverse_slice (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ y in 𝓝 0, finrank ℂ (fderiv ℂ f y).toLinearMap.range ≤ finrank ℂ (fderiv ℂ f 0).toLinearMap.range)
    (hp : AnalyticAt ℂ p 0) (hs : ∀ w, ∃ v, fderiv ℂ f 0 v = 0 ∧ fderiv ℂ p 0 v = w) :
    ∃ R : E → E, AnalyticAt ℂ R 0 ∧ R 0 = 0 ∧ ∀ᶠ t in 𝓝 0, f (R t) = f t ∧ p (R t) = p 0 := by
  obtain ⟨P,g,hg,hg₀,he,hrec⟩ := ConstantRank.exists_slice hf hr
  let U := (fderiv ℂ f 0).toLinearMap.range
  let A := P ∘ f
  let D := P.comp (fderiv ℂ f 0)
  have hA : AnalyticAt ℂ A 0 := (P.analyticAt _).comp hf
  have hD : HasFDerivAt A D 0 := P.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt
  have hsur : Function.Surjective D := by
    have h₀ : HasFDerivAt A D (g (A 0)) := by rw [show g (A 0) = 0 from hg₀]; exact hD
    have h := (h₀.comp _ hg.differentiableAt.hasFDerivAt).unique ((hasFDerivAt_id (A 0)).congr_of_eventuallyEq he)
    exact fun w => ⟨fderiv ℂ g (A 0) w,DFunLike.congr_fun h w⟩
  let T := fun t => (A t,p t)
  have hT : AnalyticAt ℂ T 0 := hA.prod hp
  have hdim : finrank ℂ (U × H) ≤ finrank ℂ (fderiv ℂ T 0).toLinearMap.range := by
    have hi : Function.Surjective (fderiv ℂ T 0) := by
      rw [show fderiv ℂ T 0 = _ from (hD.prodMk hp.differentiableAt.hasFDerivAt).fderiv]
      rintro ⟨w,u⟩
      obtain ⟨v,hv⟩ := hsur w
      obtain ⟨z,hz,hz'⟩ := hs (u - fderiv ℂ p 0 v)
      have h₀ : D z = 0 := by simp only [D,ContinuousLinearMap.comp_apply,hz,map_zero]
      refine ⟨v+z,?_⟩
      change (D (v+z),fderiv ℂ p 0 (v+z)) = _
      rw [map_add,hv,h₀,add_zero,map_add,hz',add_sub_cancel]
    rw [LinearMap.range_eq_top.mpr hi,finrank_top]
  obtain ⟨s,hsa,hs₀,hsec⟩ := section_of_factor (p := T) hT analyticAt_id (.of_forall fun _ => rfl) hdim
  let K := fun t => (A t,p 0)
  let R := s ∘ K
  have hK : AnalyticAt ℂ K 0 := hA.prod analyticAt_const
  have hR : AnalyticAt ℂ R 0 := hsa.comp_of_eq hK rfl
  have h₀ : R 0 = 0 := hs₀
  refine ⟨R,hR,h₀,?_⟩
  filter_upwards [hK.continuousAt.tendsto.eventually hsec,hrec,(h₀ ▸ hR.continuousAt.tendsto).eventually hrec]
    with t he h h'
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact ⟨h'.trans ((congrArg (f ∘ g) h₁).trans h.symm),h₂⟩

end ZilberPink.Coordinates.Jets
