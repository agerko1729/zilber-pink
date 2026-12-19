import ZilberPink.RectangleResidual
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Eliminating a quadratic error by subdivision of the threshold interval
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

theorem monotone_threshold {f : ℝ → ℝ} (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → f s ≤ f t + (t-s)^2) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → f s ≤ f t := by
  have H (n : ℕ) : ∀ s t : ℝ, 0 ≤ s → s ≤ t → f s ≤ f t + (1/2 : ℝ)^n*(t-s)^2 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro s t hs hst
      have hl := ih s ((s+t)/2) hs (by linarith)
      have hu := ih ((s+t)/2) t (by linarith) (by linarith)
      rw [pow_succ]
      linarith only [hl,hu]
  intro s t hs hst
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have ht := (he.mul_const ((t-s)^2)).const_add (f t)
  simpa only [zero_mul,add_zero] using ge_of_tendsto ht (.of_forall fun n => H n s t hs hst)

theorem secondAbove_zero_limit (P : Law) : Tendsto P.secondAbove atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => ∫ x, residual s x ^ 2 ∂P.μ) atTop (𝓝 (∫ _, (0:ℝ) ∂P.μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => x^2)
      ((eventually_ge_atTop 0).mono fun _ hs => (P.residual_sq_integrable hs).aestronglyMeasurable)
      ?_ P.sq_integrable ?_
    · filter_upwards [eventually_ge_atTop 0] with s hs
      filter_upwards [] with x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (residual_bounds hs x).1 (residual_bounds hs x).2 2).trans_eq (sq_abs x)
    filter_upwards [] with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |x|] with s hs
    simp [residual,max_eq_right (sub_nonpos.mpr hs)]
  simpa only [integral_zero] using h

end
end ZilberPink.Transport.Law
