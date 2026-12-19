import ZilberPink.LineApproxSize

/-!
# Locating a root from a nonzero second derivative

Outside the disks around the roots, the first two
derivatives of a split polynomial are controlled
by its value. Multiplicities are allowed.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

variable {t : ℂ} {r : ℝ} (hr : 0 ≤ r)

private def Response (t : ℂ) (r : ℝ) (m : ℕ) (p : Polynomial ℂ) : Prop :=
  r * ‖p.derivative.eval t‖ ≤ m * ‖p.eval t‖ ∧ r^2 * ‖p.derivative.derivative.eval t‖ ≤ (m:ℝ)^2 * ‖p.eval t‖

include hr in
private theorem response_mul {m : ℕ} {z : ℂ} (hz : r ≤ ‖t-z‖) {p : Polynomial ℂ}
    (h : Response t r m p) : Response t r (m+1) ((X-C z)*p) := by
  have he : ((X-C z)*p).derivative = p + (X-C z)*p.derivative := by simp [derivative_mul]
  have he' : ((X-C z)*p).derivative.derivative =
      p.derivative + p.derivative + (X-C z)*p.derivative.derivative := by rw [he]; simp [derivative_mul,add_assoc]
  unfold Response
  rw [he',he]
  simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,norm_mul,Nat.cast_add,Nat.cast_one]
  constructor
  · have ha := norm_add_le (p.eval t) ((t-z)*p.derivative.eval t)
    rw [norm_mul] at ha
    linarith only [mul_le_mul_of_nonneg_left ha hr,mul_le_mul_of_nonneg_right hz (norm_nonneg (p.eval t)),
      mul_le_mul_of_nonneg_left h.1 (norm_nonneg (t-z))]
  · have ha := norm_add_le (p.derivative.eval t + p.derivative.eval t) ((t-z)*p.derivative.derivative.eval t)
    have hb := norm_add_le (p.derivative.eval t) (p.derivative.eval t)
    rw [norm_mul] at ha
    have h' := mul_le_mul hz h.1 (mul_nonneg hr (norm_nonneg _)) (norm_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg r),mul_le_mul_of_nonneg_left hb (sq_nonneg r),
      h',mul_le_mul_of_nonneg_left h.2 (norm_nonneg (t-z)),mul_nonneg (norm_nonneg (t-z)) (norm_nonneg (p.eval t))]

include hr in
private theorem response_prod (c : ℂ) (s : Multiset ℂ) (h : ∀ z ∈ s, r ≤ ‖t-z‖) :
    Response t r s.card (C c * (s.map (fun z => X-C z)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp [Response]
  | @cons z s ih =>
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,mul_left_comm]
    exact response_mul hr (h _ (by simp)) (ih (fun a ha => h a (by simp [ha])))

include hr in
theorem root_of_second {p : Polynomial ℂ} (hp : p ≠ 0)
    (h : (p.natDegree:ℝ)^2 * ‖p.eval t‖ < r^2 * ‖p.derivative.derivative.eval t‖) :
    ∃ z : ℂ, p.eval z = 0 ∧ ‖t-z‖ < r := by
  by_contra! hn
  have h' := response_prod hr p.leadingCoeff p.roots (fun z hz => hn z ((mem_roots hp).mp hz))
  rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots,← (IsAlgClosed.splits p).eq_prod_roots] at h'
  exact h.not_ge h'.2

end
end ZilberPink.Precision.LineApprox
