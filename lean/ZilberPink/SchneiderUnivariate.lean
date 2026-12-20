import ZilberPink.SchneiderDegrees
import Mathlib.Analysis.Analytic.Order

/-!
# Order bound for a polynomial at a locally unramified analytic parameter
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

variable {f g : ℂ → ℂ}

theorem analytic_poly (p : Polynomial ℂ) (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun t => p.eval (f t)) 0 := by
  simp_rw [eval_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (hf.pow k)

theorem order_poly (hf : AnalyticAt ℂ f 0) (hd : deriv f 0 ≠ 0) (p : Polynomial ℂ) (hp : p ≠ 0) :
    analyticOrderAt (fun t => p.eval (f t)) 0 ≤ (p.natDegree : ℕ∞) := by
  generalize h : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases he : p.eval (f 0) = 0
    swap
    · rw [(analytic_poly p hf).analyticOrderAt_eq_zero.mpr he]
      exact zero_le
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr he
    have hn : q ≠ 0 := fun e => hp (by rw [hq,e,mul_zero])
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at h
    have hs := ih q.natDegree (by omega) q hn rfl
    have ht : (fun t => p.eval (f t)) = (fun t => f t - f 0) * (fun t => q.eval (f t)) := by
      funext t
      simp [hq]
    rw [ht,analyticOrderAt_mul (hf.fun_sub analyticAt_const) (analytic_poly q hf),
      hf.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd,← h,Nat.cast_add,Nat.cast_one]
    exact add_le_add le_rfl hs

theorem positive_size {P : Bivar} (hp : P ≠ 0) (hu : ¬ IsUnit P) : 0 < size P := by
  by_contra h
  have he : P.natDegree = 0 ∧ innerDegree P = 0 := by unfold size at h; omega
  have h₁ := eq_C_of_natDegree_eq_zero he.1
  have h₂ := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((degree_le_inner P 0).trans_eq he.2))
  have hs : (P.coeff 0).coeff 0 ≠ 0 := fun hz => hp (by rw [h₁,h₂,hz,map_zero,map_zero])
  apply hu
  rw [h₁,h₂]
  exact ((isUnit_iff_ne_zero.mpr hs).map C).map C
end
end ZilberPink.Schneider
