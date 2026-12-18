import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tangent images along a fiber of a holomorphic map

At a local maximum of derivative rank, split the source using the
range and kernel of the derivative. In local coordinates the projection
of the map onto its tangent image is the first coordinate. The rank
bound forces the map to be constant along the second coordinate.
-/

namespace ZilberPink.ConstantRank

open Filter Metric Module
open scoped Topology

variable {E F A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]

private theorem split (D : E →L[ℂ] F) :
    ∃ (P : F →L[ℂ] D.toLinearMap.range) (K : E →L[ℂ] D.toLinearMap.ker)
      (e : E ≃L[ℂ] D.toLinearMap.range × D.toLinearMap.ker),
      (P.comp D).prod K = e.toContinuousLinearMap := by
  let U := D.toLinearMap.range
  let V := D.toLinearMap.ker
  let P := LinearMap.toContinuousLinearMap U.subtype.leftInverse
  let K := LinearMap.toContinuousLinearMap V.subtype.leftInverse
  let T := (P.comp D).prod K
  have hP (x : U) : P x = x := LinearMap.leftInverse_apply_of_inj U.ker_subtype x
  have hK (x : V) : K x = x := LinearMap.leftInverse_apply_of_inj V.ker_subtype x
  have hi : Function.Injective T.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hd : P (D x) = 0 := congrArg Prod.fst hx
    have hv : K x = 0 := congrArg Prod.snd hx
    have hz : D x = 0 := congrArg Subtype.val ((hP ⟨_, x, rfl⟩).symm.trans hd)
    exact congrArg Subtype.val ((hK ⟨x, hz⟩).symm.trans hv)
  have hd : finrank ℂ E = finrank ℂ (U × V) := by
    rw [finrank_prod, D.toLinearMap.finrank_range_add_finrank_ker]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  let e := (LinearEquiv.ofBijective T.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  exact ⟨P, K, e, rfl⟩

private theorem vertical (T : A × B →L[ℂ] F) (P : F →L[ℂ] A)
    (he : P.comp T = ContinuousLinearMap.fst ℂ A B)
    (hr : finrank ℂ T.toLinearMap.range ≤ finrank ℂ A) (b : B) : T (0, b) = 0 := by
  let Q := P.toLinearMap.domRestrict T.toLinearMap.range
  have hs : Function.Surjective Q := fun a =>
    ⟨⟨_, (a, 0), rfl⟩, DFunLike.congr_fun he (a, 0)⟩
  have hd := hr.antisymm (LinearMap.finrank_le_finrank_of_surjective hs)
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  have hz : Q ⟨T (0, b), (0, b), rfl⟩ = 0 := DFunLike.congr_fun he (0, b)
  exact congrArg Subtype.val (hi (hz.trans Q.map_zero.symm))

private theorem slices {H : A × B → F} {a : A} {b : B} (P : F →L[ℂ] A)
    (hH : AnalyticAt ℂ H (a, b)) (he : P ∘ H =ᶠ[𝓝 (a, b)] Prod.fst)
    (hr : ∀ᶠ y in 𝓝 (a, b), finrank ℂ (fderiv ℂ H y).toLinearMap.range ≤ finrank ℂ A) :
    ∀ᶠ y in 𝓝 (a, b), H y = H (y.1, b) := by
  haveI := FiniteDimensional.complete ℂ F
  have hz : ∀ᶠ y in 𝓝 (a, b), HasFDerivAt (fun t => H (y.1, t)) (0 : B →L[ℂ] F) y.2 := by
    filter_upwards [hH.eventually_analyticAt, he.eventuallyEq_nhds, hr] with y hD he' hr'
    have h := hD.differentiableAt.hasFDerivAt
    have hp := (P.hasFDerivAt.comp y h).unique (hasFDerivAt_fst.congr_of_eventuallyEq he')
    have ht : HasFDerivAt (fun t : B => (y.1, t)) (ContinuousLinearMap.inr ℂ A B) y.2 :=
      (hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id _)
    have hv : (fderiv ℂ H y).comp (ContinuousLinearMap.inr ℂ A B) = 0 :=
      ContinuousLinearMap.ext fun t => vertical _ P hp hr' t
    rw [← hv]
    exact h.comp y.2 ht
  obtain ⟨r, hr, hv⟩ := Metric.mem_nhds_iff.mp hz
  rw [← ball_prod_same] at hv
  filter_upwards [ball_mem_nhds (a, b) hr] with y hy
  rw [← ball_prod_same] at hy
  have hd (t : B) (ht : t ∈ ball b r) :
      HasFDerivAt (fun s => H (y.1, s)) (0 : B →L[ℂ] F) t := hv (a := (y.1, t)) ⟨hy.1, ht⟩
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball b r).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).fderiv) hy.2 (mem_ball_self hr)

variable {f : E → F} {x : E}

private theorem factor (hf : AnalyticAt ℂ f x) (P : F →L[ℂ] A) (K : E →L[ℂ] B)
    (e : E ≃L[ℂ] A × B) (he : (P.comp (fderiv ℂ f x)).prod K = e.toContinuousLinearMap)
    (hr : ∀ᶠ y in 𝓝 x, finrank ℂ (fderiv ℂ f y).toLinearMap.range ≤ finrank ℂ A) :
    ∃ g : A → E, AnalyticAt ℂ g (P (f x)) ∧ g (P (f x)) = x ∧
      (∀ᶠ a in 𝓝 (P (f x)), P (f (g a)) = a) ∧ f =ᶠ[𝓝 x] fun y => f (g (P (f y))) := by
  haveI := FiniteDimensional.complete ℂ F
  haveI := FiniteDimensional.complete ℂ E
  let J : E → A × B := fun y => (P (f y), K y)
  have hJ : AnalyticAt ℂ J x := ((P.analyticAt _).comp hf).prod (K.analyticAt x)
  have hD : HasStrictFDerivAt J e.toContinuousLinearMap x := by
    rw [← he]
    exact (P.hasStrictFDerivAt.comp x hf.hasStrictFDerivAt).prodMk K.hasStrictFDerivAt
  let L := hD.localInverse J e x
  have hL : AnalyticAt ℂ L (J x) :=
    (hD.toOpenPartialHomeomorph J).analyticAt_symm' hD.mem_toOpenPartialHomeomorph_source
      hJ hD.hasFDerivAt.fderiv
  have hx : L (J x) = x := hD.localInverse_apply_image
  have ht : Tendsto L (𝓝 (J x)) (𝓝 x) := hD.localInverse_tendsto
  have hH : AnalyticAt ℂ (f ∘ L) (J x) := hf.comp_of_eq hL hx
  have hp : P ∘ (f ∘ L) =ᶠ[𝓝 (J x)] Prod.fst :=
    hD.eventually_right_inverse.mono fun _ hy => congrArg Prod.fst hy
  have hr' : ∀ᶠ y in 𝓝 (J x), finrank ℂ (fderiv ℂ (f ∘ L) y).toLinearMap.range ≤ finrank ℂ A := by
    filter_upwards [ht.eventually hf.eventually_analyticAt, hL.eventually_analyticAt,
      ht.eventually hr] with y hfy hLy hry
    apply le_trans _ hry
    apply Submodule.finrank_mono
    rw [fderiv_comp y hfy.differentiableAt hLy.differentiableAt]
    rintro _ ⟨v, rfl⟩
    exact ⟨_, rfl⟩
  have hh := slices P hH hp hr'
  let g := fun a => L (a, K x)
  have hs : AnalyticAt ℂ (fun a : A => (a, K x)) (P (f x)) := analyticAt_id.prod analyticAt_const
  have hg : AnalyticAt ℂ g (P (f x)) := hL.comp_of_eq hs rfl
  refine ⟨g, hg, hx, hs.continuousAt.eventually hp, ?_⟩
  filter_upwards [hJ.continuousAt.eventually hh, hD.eventually_left_inverse] with y hy hl
  change f (L (J y)) = f (g (P (f y))) at hy
  exact (congrArg f hl).symm.trans hy

/-- Local coordinates for the image and a holomorphic section in the source.
The parametrization `f ∘ g` recovers all nearby image points, and the linear
projection `P` recovers the parameter. -/
theorem exists_slice (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ y in 𝓝 x, finrank ℂ (fderiv ℂ f y).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ f x).toLinearMap.range) :
    let U := (fderiv ℂ f x).toLinearMap.range
    ∃ (P : F →L[ℂ] U) (g : U → E), AnalyticAt ℂ g (P (f x)) ∧ g (P (f x)) = x ∧
      (∀ᶠ a in 𝓝 (P (f x)), P (f (g a)) = a) ∧ f =ᶠ[𝓝 x] fun y => f (g (P (f y))) := by
  obtain ⟨P, K, e, he⟩ := split (fderiv ℂ f x)
  exact ⟨P, factor hf P K e he hr⟩

/-- At a local maximum of the complex derivative rank, tangent images
at nearby points on the same fiber lie in the tangent image at the center. -/
theorem range_le_on_fiber (hf : AnalyticAt ℂ f x)
    (hr : ∀ᶠ y in 𝓝 x, finrank ℂ (fderiv ℂ f y).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ f x).toLinearMap.range) :
    ∀ᶠ y in 𝓝 x, f y = f x → (fderiv ℂ f y).toLinearMap.range ≤
      (fderiv ℂ f x).toLinearMap.range := by
  haveI := FiniteDimensional.complete ℂ F
  obtain ⟨P, g, hg, hx, _, hh⟩ := exists_slice hf hr
  filter_upwards [hf.eventually_analyticAt, hh.eventuallyEq_nhds] with y hy hhy hxy
  let L := g ∘ P ∘ f
  have hyx : L y = x := by simp only [L, Function.comp_apply, hxy, hx]
  have hL : AnalyticAt ℂ L y := hg.comp_of_eq ((P.analyticAt _).comp hy) (congrArg P hxy)
  change f =ᶠ[𝓝 y] f ∘ L at hhy
  rw [hhy.fderiv_eq, fderiv_comp y (hyx.symm ▸ hf.differentiableAt) hL.differentiableAt, hyx]
  rintro _ ⟨v, rfl⟩
  exact ⟨_, rfl⟩

end ZilberPink.ConstantRank
