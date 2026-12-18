import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Descent through a power of a local curve coordinate

A positive power of a coordinate maps neighborhoods onto
neighborhoods. Analyticity after pullback implies continuity
at the center and analyticity off the center, so the remaining
singularity is removable.
-/

namespace ZilberPink.ComplexGerms

open Filter
open scoped Topology

variable {n : ℕ} {p : ℂ → ℂ}

private theorem map_nhds_pow (hn : 0 < n) :
    map (fun z : ℂ => z ^ n) (𝓝 0) = 𝓝 0 := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z ^ n) 0 := analyticAt_id.fun_pow _
  have ht := ha.continuousAt.tendsto
  simp only [zero_pow hn.ne'] at ht
  refine le_antisymm ht ?_
  rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
  · obtain ⟨z, hz, he⟩ := (eventually_mem_nhdsWithin.and (h.filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))).exists
    exact (pow_ne_zero n hz (he.trans (zero_pow hn.ne'))).elim
  · simpa only [zero_pow hn.ne'] using h

theorem map_nhds_parameter (hn : 0 < n) (hp : AnalyticAt ℂ p 0) (h₀ : p 0 = 0) (hd : deriv p 0 ≠ 0) :
    map (fun z => p z ^ n) (𝓝 0) = 𝓝 0 := by
  change map ((fun z : ℂ => z ^ n) ∘ p) (𝓝 0) = 𝓝 0
  rw [← map_map, hp.hasStrictDerivAt.map_nhds_eq hd, h₀, map_nhds_pow hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E}

theorem analyticAt_of_comp_pow (hn : 0 < n) (h : AnalyticAt ℂ (f ∘ fun z => z ^ n) 0) :
    AnalyticAt ℂ f 0 := by
  have hc : ContinuousAt f 0 := by
    change map f (𝓝 0) ≤ 𝓝 (f 0)
    rw [← map_nhds_pow hn, map_map]
    simpa only [Function.comp_apply, zero_pow hn.ne'] using h.continuousAt.tendsto
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → DifferentiableAt ℂ f w := by
    rw [← map_nhds_pow hn]
    change ∀ᶠ z in 𝓝 (0 : ℂ), z ^ n ≠ 0 → DifferentiableAt ℂ f (z ^ n)
    filter_upwards [h.eventually_analyticAt] with z hz he
    have hz' : z ≠ 0 := fun h => he (by rw [h, zero_pow hn.ne'])
    have hd : deriv (fun u : ℂ => u ^ n) z ≠ 0 := by
      rw [(hasDerivAt_pow n z).deriv]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz')
    exact ((analyticAt_comp_iff_of_deriv_ne_zero (analyticAt_id.fun_pow _) hd).mp hz).differentiableAt
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (eventually_nhdsWithin_iff.mpr he) hc

/-- A function on the orbit parameter is holomorphic if its
pullback is holomorphic. This includes vector-valued functions. -/
theorem analyticAt_of_comp_parameter (hn : 0 < n) (hp : AnalyticAt ℂ p 0) (h₀ : p 0 = 0)
    (hd : deriv p 0 ≠ 0) (h : AnalyticAt ℂ (f ∘ fun z => p z ^ n) 0) :
    AnalyticAt ℂ f 0 := by
  apply analyticAt_of_comp_pow hn
  have he : AnalyticAt ℂ ((f ∘ fun z => z ^ n) ∘ p) 0 := h
  simpa only [h₀] using (analyticAt_comp_iff_of_deriv_ne_zero hp hd).mp he

end ZilberPink.ComplexGerms
