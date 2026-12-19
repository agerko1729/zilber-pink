import ZilberPink.LegendreODEKernel
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Twice differentiating the complete elliptic integral under the integral sign
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

variable {z : ℂ}

open MeasureTheory Metric

private theorem continuous_slice {F : ℂ → ℝ → ℂ} (h : ∀ t, ContinuousAt (uncurry F) (z,t)) :
    Continuous (F z) := continuous_iff_continuousAt.mpr fun t =>
  (h t).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl

theorem integrable_kernels (h : z ∈ domain) :
    IntervalIntegrable (kernel z) volume 0 (Real.pi/2) ∧
    IntervalIntegrable (firstKernel z) volume 0 (Real.pi/2) ∧
    IntervalIntegrable (secondKernel z) volume 0 (Real.pi/2) :=
  ⟨(continuous_slice fun t => (kernel_continuity h t).1).intervalIntegrable _ _,
    (continuous_slice fun t => (kernel_continuity h t).2.1).intervalIntegrable _ _,
    (continuous_slice fun t => (kernel_continuity h t).2.2).intervalIntegrable _ _⟩

private theorem derivative_integral {F G : ℂ → ℝ → ℂ} (hz : z ∈ domain)
    (hf : ∀ w ∈ domain, ∀ t, ContinuousAt (uncurry F) (w,t))
    (hg : ∀ w ∈ domain, ∀ t, ContinuousAt (uncurry G) (w,t))
    (hd : ∀ w ∈ domain, ∀ t, HasDerivAt (fun x => F x t) (G w t) w) :
    HasDerivAt (fun x => ∫ t in (0:ℝ)..Real.pi/2, F x t) (∫ t in (0:ℝ)..Real.pi/2, G z t) z := by
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp (open_domain.mem_nhds hz)
  let U := closedBall z (r/2)
  have hu : U ⊆ domain := (closedBall_subset_ball (half_lt_self hr)).trans hU
  have hc : IsCompact (U ×ˢ uIcc (0:ℝ) (Real.pi/2)) := (isCompact_closedBall _ _).prod isCompact_uIcc
  have hcont : ContinuousOn (uncurry G) (U ×ˢ uIcc (0:ℝ) (Real.pi/2)) :=
    fun p hp => (hg _ (hu hp.1) _).continuousWithinAt
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hcont
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => B) (closedBall_mem_nhds z (half_pos hr)) ?_
    ((continuous_slice (hf _ hz)).intervalIntegrable _ _) (continuous_slice (hg _ hz)).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2
  · exact (open_domain.eventually_mem hz).mono fun w hw => (continuous_slice (hf w hw)).aestronglyMeasurable
  · exact .of_forall fun t ht w hw => hB (w,t) ⟨hw,uIoc_subset_uIcc ht⟩
  exact .of_forall fun t _ w hw => hd w (hu hw) t

theorem hasDerivAt_K (h : z ∈ domain) : HasDerivAt K (∫ t in (0:ℝ)..Real.pi/2, firstKernel z t) z :=
  derivative_integral h (fun _ h t => (kernel_continuity h t).1) (fun _ h t => (kernel_continuity h t).2.1)
    (fun _ h t => derivative_kernel h t)

theorem hasDerivAt_deriv_K (h : z ∈ domain) :
    HasDerivAt (deriv K) (∫ t in (0:ℝ)..Real.pi/2, secondKernel z t) z := by
  have hd := derivative_integral h (fun _ h t => (kernel_continuity h t).2.1)
    (fun _ h t => (kernel_continuity h t).2.2) (fun _ h t => derivative_firstKernel h t)
  exact hd.congr_of_eventuallyEq ((open_domain.eventually_mem h).mono fun _ h => (hasDerivAt_K h).deriv)

theorem analytic_K (h : z ∈ domain) : AnalyticAt ℂ K z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((open_domain.eventually_mem h).mono fun _ h => (hasDerivAt_K h).differentiableAt)

end
end ZilberPink.Legendre
