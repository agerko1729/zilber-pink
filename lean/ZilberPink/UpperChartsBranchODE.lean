import ZilberPink.UpperChartsLegendre
import ZilberPink.LegendreCompare
import ZilberPink.LegendreODE

/-!
# The Legendre differential equation on every branch

Compare the scalar equations on overlaps using the locally constant
integral transitions. Continuity extends the equation across the real
axis in each chart.
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

namespace Patch

variable {z : ℂ}

private def residual (f : ℂ → ℂ) (w : ℂ) :=
  w*(1-w)*deriv (deriv f) w + (1-2*w)*deriv f w - f w/4

private theorem residual_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 z] g) :
    residual f z = residual g z := by
  have hd : deriv f =ᶠ[𝓝 z] deriv g := h.eventuallyEq_nhds.mono fun _ ht => ht.deriv_eq
  rw [residual,residual,h.self_of_nhds,h.deriv_eq,hd.deriv_eq]

private theorem residual_linear {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (a b : ℂ) :
    residual (fun t => a*f t + b*g t) z = a*residual f z + b*residual g z := by
  have hd : deriv (fun t => a*f t + b*g t) =ᶠ[𝓝 z] fun t => a*deriv f t + b*deriv g t := by
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with t ht hu
    exact ((ht.differentiableAt.hasDerivAt.const_mul a).add (hu.differentiableAt.hasDerivAt.const_mul b)).deriv
  have h2 : deriv (fun t => a*deriv f t + b*deriv g t) z = a*deriv (deriv f) z + b*deriv (deriv g) z :=
    ((hf.deriv.differentiableAt.hasDerivAt.const_mul a).add (hg.deriv.differentiableAt.hasDerivAt.const_mul b)).deriv
  simp only [residual,hd.self_of_nhds,hd.deriv_eq,h2]
  ring

private theorem residual_complement (hz : z ∈ cut) : residual (fun t => Complex.I*K (1-t)) z = 0 := by
  have hd : deriv (fun t => Complex.I*K (1-t)) =ᶠ[𝓝 z] fun t => -(Complex.I*deriv K (1-t)) := by
    filter_upwards [open_cut.mem_nhds hz] with t ht
    have h := ((analytic_K ht.2).differentiableAt.hasDerivAt.comp t ((hasDerivAt_id t).const_sub 1)).const_mul Complex.I
    simpa only [Function.comp_def,id_eq,mul_neg,mul_one] using h.deriv
  have h := ((((analytic_K hz.2).deriv.differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).const_sub 1)).const_mul Complex.I).neg).deriv
  have h2 : deriv (fun t => -(Complex.I*deriv K (1-t))) z = Complex.I*deriv (deriv K) (1-z) := by
    simpa only [Function.comp_def,id_eq,mul_neg,mul_one,neg_neg,Pi.neg_def] using h
  simp only [residual,hd.self_of_nhds,hd.deriv_eq,h2]
  linear_combination Complex.I * ode_K hz.2

private theorem middle_ode (h : z ∈ cut) (j : Fin 2) : residual (fun t => middle.sol t j) z = 0 := by
  fin_cases j
  · have he : (fun t => middle.sol t 0) =ᶠ[𝓝 z] fun t => Complex.I*K (1-t) := by
      filter_upwards [open_cut.mem_nhds h] with t ht
      change tau t * (1*K t) = _
      rw [tau,one_mul,mul_assoc,div_mul_cancel₀ _ (K_ne ht.1)]
    exact (residual_congr he).trans (residual_complement h)
  · have he : (fun t => middle.sol t 1) =ᶠ[𝓝 z] K := .of_forall fun t => one_mul _
    exact (residual_congr he).trans (ode_K h.1)

private theorem nonreal_ode (i : Patch) (h : z.im ≠ 0) (j : Fin 2) :
    residual (fun t => i.sol t j) z = 0 := by
  have hm := nonreal h middle
  let T : Mat 2 := ((transition i middle z : ZMat).map (Int.castRingHom ℂ))
  have he : (fun t => i.sol t j) =ᶠ[𝓝 z] fun t => T j 0 * middle.sol t 0 + T j 1 * middle.sol t 1 := by
    filter_upwards [near_sol_transition (nonreal h i) hm] with t ht
    rw [← ht,act,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rw [residual_congr he,residual_linear (middle.analytic_sol hm 0) (middle.analytic_sol hm 1),
    middle_ode hm,middle_ode hm,mul_zero,mul_zero,add_zero]

private theorem frequently_nonreal (z : ℂ) : ∃ᶠ w in 𝓝 z, w.im ≠ 0 := by
  by_cases h : z.im = 0
  swap
  · exact (Complex.continuous_im.continuousAt.eventually_ne h).frequently
  rw [frequently_iff]
  intro U hU
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨z + (↑(ε/2) : ℂ)*Complex.I,he ?_,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  · simp [Complex.mul_im,h,hε.ne']

theorem ode_sol (i : Patch) (h : z ∈ i.region) : LegendreODE i.sol z := by
  intro j
  let f := fun t => i.sol t j
  have hf := i.analytic_sol h j
  have ha : AnalyticAt ℂ (residual f) z :=
    (((analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul hf.deriv.deriv).add
      ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul hf.deriv)).sub
      (hf.div analyticAt_const (by norm_num))
  change residual f z = 0
  by_contra hn
  obtain ⟨w,hw,hne⟩ := ((frequently_nonreal z).and_eventually (ha.continuousAt.eventually_ne hn)).exists
  exact hne (nonreal_ode i hw j)

end Patch
end
end ZilberPink.Legendre
