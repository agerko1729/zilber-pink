import ZilberPink.YDClassical
import ZilberPink.YDLimit
import ZilberPink.Energy.Variation

/-!
# From the variation inequality to the positive Laplacian

The first and second variation identities are inputs.
-/

namespace ZilberPink.Energy.Weak

open Function Filter
open scoped Topology ContDiff

variable {f : ℂ → ℝ} {x : ℂ}

theorem lap_reciprocal_of_variation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (hf : ContDiffAt ℝ 2 f x) (hp : 0 < f x) {I : ℝ} (u Z : V)
    (hE : f x = ‖u‖ ^ 2)
    (ht : inner ℂ u Z = -((⟨partialDeriv 1 f x, -partialDeriv Complex.I f x⟩ : ℂ) / 2))
    (hI : 0 ≤ I) (he : (lap f x / 4) / 2 = ‖Z‖^2 + I) :
    0 ≤ lap (reciprocal ∘ f) x := by
  have h := variation_inequality u Z hE ht hI he
  rw [norm_div,div_pow,Complex.sq_norm,Complex.normSq_apply] at h
  norm_num at h
  apply lap_reciprocal_nonnegative hf hp
  linarith

/-- The two-real-coordinate form of the second variation inequality suffices. -/
theorem flux_of_variation_limit {U : Set ℂ} {e : ℂ → ℝ} {E : ℕ → ℂ → ℝ}
    (hU : IsOpen U) (he : LocallyLipschitzOn U e) (hm : Measurable e) (hp : ∀ x ∈ U, 0 < e x)
    (hE : ∀ n, Measurable (E n)) (hpos : ∀ n x, x ∈ U → 0 < E n x)
    (hc : ∀ n x, x ∈ U → ContDiffAt ℝ 2 (E n) x)
    (hv : ∀ n x, x ∈ U →
      2 * (partialDeriv 1 (E n) x ^ 2 + partialDeriv Complex.I (E n) x ^ 2) ≤ E n x * lap (E n) x)
    (ht : ∀ x ∈ U, Tendsto (fun n => E n x) atTop (𝓝 (e x))) :
    ∃ μ : MeasureTheory.Measure ℂ, Laplacian U (reciprocal ∘ e) μ ∧
      Laplacian U (potential ∘ e) (potentialMeasure e μ) ∧
      weighted MeasureTheory.volume (density e) ≤ potentialMeasure e μ :=
  flux_of_pointwise_limit hU he hm hp hE hpos
    (fun n x hx => contDiffAt_const.div (hc n x hx) (hpos n x hx).ne')
    (fun n x hx => lap_reciprocal_nonnegative (hc n x hx) (hpos n x hx) (hv n x hx)) ht

end ZilberPink.Energy.Weak
