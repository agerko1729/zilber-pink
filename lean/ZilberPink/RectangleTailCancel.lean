import ZilberPink.RectangleTailDilation

/-!
# Cancellation of two tails sharing a reference state
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable (P Q R : Law) {a b s : ℝ}

private theorem convex_residual (x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    residual (a*s) x ^ 2 ≤ a * residual s x ^ 2 + b * x^2 := by
  have hu : residual (a*s) x ≤ a * residual s x + b * |x| := by
    have h : |x|-s ≤ residual s x := le_max_left _ _
    have hh : a * (|x|-s) + b * |x| = |x|-a*s := by rw [mul_sub,sub_add_eq_add_sub,← add_mul,he,one_mul]
    exact max_le (by rw [← hh];gcongr) (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (abs_nonneg _)))
  refine (pow_le_pow_left₀ (le_max_right _ _) hu 2).trans ?_
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (residual s x - |x|))
  rw [← sq_abs x]
  have h' := congrArg (fun t => t * (a * residual s x ^ 2 + b * |x|^2)) he
  nlinarith only [h,h']

theorem secondAbove_scale (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    P.secondAbove (a*s) ≤ a * P.secondAbove s + b * P.second := by
  have hl := (P.residual_sq_integrable hs).const_mul a
  have hr := P.sq_integrable.const_mul b
  have ht := integral_mono (P.residual_sq_integrable (mul_nonneg ha hs)) (hl.add hr)
    (fun x => convex_residual (s := s) x ha hb he)
  rw [integral_add' hl hr,integral_const_mul,integral_const_mul] at ht
  exact ht

/-- Only the law relating the two comparison states needs a small tail. -/
theorem tail_gap (h : SplitTest P Q R) (hs : 0 ≤ s) (ha : 0 < a) (hb : 0 < b) (he : a+b = 1) :
    P.secondAbove s - Q.secondAbove s ≤ b/a * Q.second + R.quadraticTail (b*s)/b := by
  have hh := h.secondAbove P Q R ha hb hs he
  have hq := div_le_div_of_nonneg_right (Q.secondAbove_scale hs ha.le hb.le he) ha.le
  have hr := div_le_div_of_nonneg_right (R.secondAbove_le_tail (mul_nonneg hb.le hs)) hb.le
  have eq : (a*Q.secondAbove s+b*Q.second)/a = Q.secondAbove s + b/a*Q.second := by
    rw [add_div,mul_div_cancel_left₀ _ ha.ne']
    ring
  rw [eq] at hq
  linarith only [hh,hq,hr]

end
end ZilberPink.Transport.Law
