import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import ZilberPink.WeierstrassRemainder

/-!
# Analytic preparation from division by variable monic polynomials

The map sending a parameter and coefficients to the parameter and
remainder has invertible derivative. Its local inverse gives analytic
coefficients killing the remainder, with central value zero.
-/

namespace ZilberPink.Coordinates.Weierstrass

open Filter
open scoped Topology

variable {d m : ℕ} {f : Vec d × ℂ → ℂ} {R : Vec d × Vec m → Vec m}
  {U : (Vec d × Vec m) × ℂ → ℂ}

/-- Solve a germ of equations in the second group of variables. -/
theorem solve_remainder (hR : AnalyticAt ℂ R 0) (hr : R 0 = 0)
    (hi : Function.Injective (fun v : Vec m => fderiv ℂ R 0 (0, v))) :
    ∃ c : Vec d → Vec m, AnalyticAt ℂ c 0 ∧ c 0 = 0 ∧ ∀ᶠ t in 𝓝 0, R (t, c t) = 0 := by
  let P := ContinuousLinearMap.fst ℂ (Vec d) (Vec m)
  let J := fun t => (P t, R t)
  let D := P.prod (fderiv ℂ R 0)
  have hD : Function.Injective D.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a, b⟩ h
    have ha : a = 0 := congrArg Prod.fst h
    have hb : fderiv ℂ R 0 (a, b) = 0 := congrArg Prod.snd h
    rw [ha] at hb
    exact Prod.ext ha (hi (hb.trans (map_zero (fderiv ℂ R 0)).symm))
  let e := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hD, LinearMap.surjective_of_injective hD⟩).toContinuousLinearEquiv
  have hJ : AnalyticAt ℂ J 0 := (P.analyticAt _).prod hR
  have h : HasStrictFDerivAt J e.toContinuousLinearMap 0 := P.hasStrictFDerivAt.prodMk hR.hasStrictFDerivAt
  let L := h.localInverse J e 0
  have he : J 0 = 0 := Prod.ext rfl hr
  have hL : AnalyticAt ℂ L (J 0) :=
    (h.toOpenPartialHomeomorph J).analyticAt_symm' h.mem_toOpenPartialHomeomorph_source
      hJ h.hasFDerivAt.fderiv
  have h₀ : L 0 = 0 := (congrArg L he.symm).trans h.localInverse_apply_image
  let c := fun t => (L (t, 0)).2
  have hp : AnalyticAt ℂ (fun t : Vec d => (t, (0 : Vec m))) 0 := analyticAt_id.prod analyticAt_const
  refine ⟨c, analyticAt_snd.comp (hL.comp_of_eq hp he.symm), congrArg Prod.snd h₀, ?_⟩
  have ht : Tendsto (fun t : Vec d => (t, (0 : Vec m))) (𝓝 0) (𝓝 (J 0)) := by
    rw [he]
    exact hp.continuousAt.tendsto
  filter_upwards [ht.eventually h.eventually_right_inverse] with t h'
  have hx : (L (t, 0)).1 = t := congrArg Prod.fst h'
  have hy : R (L (t, 0)) = 0 := congrArg Prod.snd h'
  rwa [show L (t, 0) = (t, c t) from Prod.ext hx rfl] at hy

/-- A germ of finite order in the last variable is a monic
polynomial times an analytic unit if it admits analytic division
by the family of monic polynomials of that degree. -/
theorem preparation_of_division (hf : AnalyticAt ℂ f 0)
    (ho : analyticOrderAt (fun z : ℂ => f (0, z)) 0 = (m : ℕ∞))
    (hR : AnalyticAt ℂ R 0) (hU : AnalyticAt ℂ U 0)
    (he : ∀ᶠ p in 𝓝 0, f (p.1.1, p.2) = lower (R p.1) p.2 + monic p.1.2 p.2 * U p) :
    ∃ (c : Vec d → Vec m) (g : Vec d × ℂ → ℂ), AnalyticAt ℂ c 0 ∧ c 0 = 0 ∧
      AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧ ∀ᶠ p in 𝓝 0, f p = monic (c p.1) p.2 * g p := by
  obtain ⟨hr, hu⟩ := division_center hf ho hU he
  obtain ⟨c, hc, h₀, hrc⟩ := solve_remainder hR hr (division_bijective hR hU hu he).1
  let s := fun p : Vec d × ℂ => ((p.1, c p.1), p.2)
  have hs : AnalyticAt ℂ s 0 := (analyticAt_fst.prod (hc.comp_of_eq analyticAt_fst rfl)).prod analyticAt_snd
  have hs₀ : s 0 = 0 := Prod.ext (Prod.ext rfl h₀) rfl
  refine ⟨c, U ∘ s, hc, h₀, hU.comp_of_eq hs hs₀, by simpa only [Function.comp_apply, hs₀] using hu, ?_⟩
  have ht : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hs₀] using hs.continuousAt.tendsto
  filter_upwards [ht.eventually he, (continuous_fst.tendsto (0 : Vec d × ℂ)).eventually hrc] with p hp hz
  change f p = lower (R (p.1, c p.1)) p.2 + monic (c p.1) p.2 * U (s p) at hp
  rw [hz, lower_zero, zero_add] at hp
  exact hp

end ZilberPink.Coordinates.Weierstrass
