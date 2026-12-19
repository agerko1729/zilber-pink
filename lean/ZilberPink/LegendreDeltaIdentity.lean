import ZilberPink.LegendreDeltaFunction
import ZilberPink.LegendreDeltaDerivative

/-!
# The discriminant quotient and the Legendre parameter

At the cusp the zero order of the nome is one and its
leading coefficient is 1/16. The identity below includes
the branch change for real parameters outside the cut.
-/

namespace ZilberPink.Legendre.Delta

open Function Set Filter
open scoped Topology
noncomputable section

namespace Expansion

variable (E : Expansion) {x : ℂ}

theorem quotient_mul_S (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    quotient x * quotient (S x)^2 = 4096 * (1-x)^(3*E.m) := by
  have ha : (E.a 0)⁻¹^3 = 4096 := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_left E.coeff_cube
  have hx : S x ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hy : S x ≠ 1 := by simpa [S] using h₀
  have he : x^2/(1-x) * ((1-x)^2/x)^2 = (1-x)^3 := by field_simp
  rw [E.quotient_eq h₀ h₁,E.quotient_eq hx hy,S,sub_sub_cancel,mul_pow,pow_right_comm _ E.m 2]
  rw [mul_mul_mul_comm,← pow_succ',ha,← mul_pow,he,pow_mul]

theorem cuspFactor_eq : (cuspFactor ∘ E.q) =ᶠ[𝓝 0] (fun x => (1-x)^(3*E.m)) := by
  have ha := analytic_cuspFactor.comp_of_eq E.analytic_q E.q_zero
  have hb : AnalyticAt ℂ (fun x : ℂ => (1-x)^(3*E.m)) 0 := analytic_S.pow _
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,E.eqn.eventually_nhds] with x ha hb hh
  apply eq_of_nonreal ha.continuousAt hb.continuousAt
  filter_upwards [hh] with t ht hn
  have hs : (S t).im ≠ 0 := by simpa [S_im] using hn
  have hp : 0 < (tau t).im := Patch.middle.positive_value (cut_nonreal hn)
  have he := E.quotient_mul_S (nonreal_ne_zero hn) (nonreal_ne_one hn)
  rw [quotient_nonreal hn,quotient_nonreal hs,tau_S (cut_nonreal hn),h_neg_inv hp,
    h_mul_g_sq hp,ht (cut_nonreal hn)] at he
  exact mul_left_cancel₀ (by norm_num : (4096:ℂ) ≠ 0) he

theorem derivative_eq : 48 * (E.m:ℂ) * 0^(E.m-1) * E.a 0 = 3 * E.m := by
  have hq : HasDerivAt E.q ((E.m:ℂ) * 0^(E.m-1) * E.a 0) 0 := by
    have h := ((hasDerivAt_id (0:ℂ)).pow E.m).mul E.analytic.differentiableAt.hasDerivAt
    exact h.congr_deriv (by simp [E.pos.ne'])
  have hf := (cuspFactor_deriv.comp_of_eq 0 hq E.q_zero.symm).deriv
  have ha : HasDerivAt (fun t : ℂ => (1-t)^(3*E.m)) (- (3 * (E.m:ℂ))) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_sub 1).pow (3*E.m)
  rw [E.cuspFactor_eq.deriv_eq,ha.deriv] at hf
  linear_combination hf

theorem order_one : E.m = 1 := by
  by_contra hn
  have hp := E.pos
  have he := E.derivative_eq
  rw [zero_pow (by omega : E.m-1 ≠ 0),mul_zero,zero_mul] at he
  exact mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) (Nat.cast_ne_zero.mpr hp.ne') he.symm

theorem coeff_eq : E.a 0 = 1/16 := by
  have he := E.derivative_eq
  rw [E.order_one] at he
  norm_num at he
  linear_combination he / 48

end Expansion

theorem quotient_eq {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    quotient x = 16 * x^2 / (1-x) := by
  obtain ⟨E⟩ := exists_expansion
  rw [E.quotient_eq h₀ h₁,E.order_one,E.coeff_eq,pow_one,one_div,inv_inv,mul_div_assoc]

theorem h_tau {x : ℂ} (hx : x ∈ cut) : h (tau x) = 16 * x^2 / (1-x) := by
  rw [← quotient_eq (cut_ne_zero hx) (cut_ne_one hx)]
  apply eq_of_nonreal ((analytic_h (tau_upper hx.1 hx.2)).comp (analytic_tau hx)).continuousAt
    (analytic_quotient (cut_ne_zero hx) (cut_ne_one hx)).continuousAt
  exact .of_forall fun _ he => (quotient_nonreal he).symm

end
end ZilberPink.Legendre.Delta
