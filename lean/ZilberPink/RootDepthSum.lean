import ZilberPink.RootCollision

/-!
# Total negative logarithmic distance

A lower bound on the discriminant and an upper bound
on the sum of logarithmic root magnitudes give a
square-root bound on total depth after one depth loss.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

variable (s : Finset ℂ) (t : ℂ) {L : ℝ}

private theorem depth_sq (hx : ∀ x ∈ s, depth t x ≤ L) :
    (∑ x ∈ s, depth t x)^2 ≤ L *
      ((s.card:ℝ)^2 + 2 * s.card * (∑ x ∈ s, growth x) -
        (∑ x ∈ s, ∑ y ∈ s, Real.log ‖x-y‖) + ∑ x ∈ s, depth t x) := by
  classical
  rw [pow_two,Finset.sum_mul_sum]
  calc
    _ ≤ ∑ x ∈ s, ∑ y ∈ s, L * (1 + growth x + growth y - Real.log ‖x-y‖ +
        if x = y then depth t x else 0) :=
      Finset.sum_le_sum fun x h => Finset.sum_le_sum fun y h' => depth_product (hx x h) (hx y h')
    _ = _ := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq,Finset.sum_ite_mem,Finset.inter_self]
      ring

private theorem quadratic {A H L : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (h : A^2 ≤ L*(H^2 + A)) : A ≤ L + H * Real.sqrt L := by
  by_contra! hh
  have h₀ : 0 ≤ H * Real.sqrt L := by positivity
  have ha : H * Real.sqrt L < A-L := by linarith
  have hb : (H * Real.sqrt L)^2 < (A-L)^2 := pow_lt_pow_left₀ ha h₀ two_ne_zero
  rw [mul_pow,Real.sq_sqrt hL] at hb
  nlinarith only [hb,h,mul_nonneg hL (h₀.trans ha.le)]

theorem sum_depth {c H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) (hx : ∀ x ∈ s, Real.exp (-L) ≤ ‖t-x‖)
    (hg : c + ∑ x ∈ s, growth x ≤ H)
    (hr : 0 ≤ 2 * (s.card:ℝ) * c + ∑ x ∈ s, ∑ y ∈ s, Real.log ‖x-y‖) :
    ∑ x ∈ s, depth t x ≤ L + ((s.card:ℝ) + H) * Real.sqrt L := by
  apply quadratic hL (by positivity)
  refine (depth_sq s t (fun x h => depth_le hL (hx x h))).trans (mul_le_mul_of_nonneg_left ?_ hL)
  have h := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * (s.card:ℝ) by positivity)
  nlinarith only [h,hr,sq_nonneg H]

end
end ZilberPink.Precision.LineApprox
