import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import ZilberPink.ConstantRank

/-!
# Real parameters for a complex image germ

At a local maximum of the complex rank, the image admits coordinates
obtained by linear projection. If a real subspace of parameters gives
the same differential image, the projected map restricted to that
subspace is a real submersion at the origin.
-/

namespace ZilberPink.ConstantRank

open Filter Module Set
open scoped Topology

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    {f : E → F}

/-- Given any neighborhood of zero, the values at all sufficiently
small complex parameters are attained on the real subspace in
that neighborhood. -/
theorem exists_real_parameters_near (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ y in 𝓝 0, finrank ℂ (fderiv ℂ f y).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ f 0).toLinearMap.range)
    (S : Submodule ℝ E) (hS : ∀ v, ∃ u ∈ S, fderiv ℂ f 0 u = fderiv ℂ f 0 v)
    {Q : E → Prop} (hQ : ∀ᶠ u in 𝓝 (0 : E), Q u) :
    ∀ᶠ v in 𝓝 (0 : E), ∃ u ∈ S, Q u ∧ f u = f v := by
  let U := (fderiv ℂ f 0).toLinearMap.range
  obtain ⟨P, g, hg, hg₀, he, hrec⟩ := exists_slice hf hr
  let H := P ∘ f
  let D := P.comp (fderiv ℂ f 0)
  haveI := FiniteDimensional.complete ℂ F
  have hH : HasStrictFDerivAt H D 0 := P.hasStrictFDerivAt.comp 0 hf.hasStrictFDerivAt
  have hD : Function.Surjective D := by
    have hcomp : HasFDerivAt (H ∘ g) (D.comp (fderiv ℂ g (H 0))) (H 0) := by
      have hA : HasFDerivAt H D (g (H 0)) := by
        rw [show g (H 0) = 0 from hg₀]
        exact hH.hasFDerivAt
      exact hA.comp _ hg.differentiableAt.hasFDerivAt
    have hi := hcomp.unique ((hasFDerivAt_id (H 0)).congr_of_eventuallyEq he)
    exact fun w => ⟨fderiv ℂ g (H 0) w, DFunLike.congr_fun hi w⟩
  let T := (D.restrictScalars ℝ).comp S.subtypeL
  have hT : T.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro w
    obtain ⟨v, hv⟩ := hD w
    obtain ⟨u, hu, heq⟩ := hS v
    exact ⟨⟨u, hu⟩, (congrArg P heq).trans hv⟩
  let A := H ∘ S.subtypeL
  have hA : HasStrictFDerivAt A T 0 := by
    have hh : HasStrictFDerivAt H (D.restrictScalars ℝ) (S.subtypeL 0) := hH.restrictScalars ℝ
    exact hh.comp 0 S.subtypeL.hasStrictFDerivAt
  haveI := FiniteDimensional.trans ℝ ℂ E
  haveI := FiniteDimensional.complete ℝ S
  haveI := FiniteDimensional.complete ℂ U
  have hmap : map A (𝓝 0) = 𝓝 (H 0) := hA.map_nhds_eq_of_surj hT
  let V := {s : S | Q s ∧ f s = f (g (H s))}
  have hV : V ∈ 𝓝 (0 : S) := (S.subtypeL.continuous.tendsto 0).eventually (hQ.and hrec)
  have him : A '' V ∈ 𝓝 (H 0) := hmap ▸ image_mem_map hV
  filter_upwards [hrec, hH.continuousAt.eventually him] with v hv hv'
  obtain ⟨u, ⟨hu, heq⟩, hu'⟩ := hv'
  exact ⟨u, u.property, hu, heq.trans ((congrArg (f ∘ g) hu').trans hv.symm)⟩

/-- At a local maximum of the rank, a real parameter subspace covering
the differential image also covers the image of the complex germ. -/
theorem exists_real_parameters (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ y in 𝓝 0, finrank ℂ (fderiv ℂ f y).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ f 0).toLinearMap.range)
    (S : Submodule ℝ E) (hS : ∀ v, ∃ u ∈ S, fderiv ℂ f 0 u = fderiv ℂ f 0 v) :
    ∀ᶠ v in 𝓝 (0 : E), ∃ u ∈ S, f u = f v := by
  filter_upwards [exists_real_parameters_near hf hr S hS (Eventually.of_forall fun _ => True.intro)]
    with v hv
  obtain ⟨u, hu, _, he⟩ := hv
  exact ⟨u, hu, he⟩

end ZilberPink.ConstantRank
