import ZilberPink.YYSecondMoment

/-!
# Truncated first and second moments of the absolute relative variable
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

def firstAbove (P : Law) (s : ℝ) := P.test false s + P.test true s
def secondAbove (P : Law) (s : ℝ) := ∫ x, residual s x ^ 2 ∂P.μ

theorem secondAbove_zero (P : Law) : P.secondAbove 0 = P.second := by
  simp [secondAbove,second,residual]

theorem secondAbove_nonneg (P : Law) (s : ℝ) : 0 ≤ P.secondAbove s :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem secondAbove_le_tail (P : Law) {s : ℝ} (hs : 0 ≤ s) : P.secondAbove s ≤ P.quadraticTail s :=
  integral_mono (P.residual_sq_integrable hs) (P.tail_integrable s) (residual_sq_le_tail hs)

theorem secondAbove_le_second (P : Law) {s : ℝ} (hs : 0 ≤ s) : P.secondAbove s ≤ P.second := by
  apply integral_mono (P.residual_sq_integrable hs) P.sq_integrable
  intro x
  obtain ⟨h,h'⟩ := residual_bounds hs x
  exact (pow_le_pow_left₀ h h' 2).trans_eq (sq_abs x)

private theorem step {s t : ℝ} (h : s ≤ t) (x : ℝ) :
    0 ≤ residual t x ^ 2 - residual s x ^ 2 + 2*(t-s)*residual s x ∧
      residual t x ^ 2 - residual s x ^ 2 + 2*(t-s)*residual s x ≤ (t-s)^2 := by
  unfold residual
  by_cases ht : 0 ≤ |x|-t
  · rw [max_eq_left ht,max_eq_left (by linarith : 0 ≤ |x|-s)]
    constructor <;> nlinarith only [sq_nonneg (t-s)]
  rw [max_eq_right (le_of_not_ge ht)]
  by_cases hs : 0 ≤ |x|-s
  · rw [max_eq_left hs]
    constructor
    · nlinarith only [mul_nonneg hs (by linarith : 0 ≤ 2*(t-s)-(|x|-s))]
    · nlinarith only [sq_nonneg (t-|x|)]
  rw [max_eq_right (le_of_not_ge hs)]
  simp [sq_nonneg]

theorem secondAbove_step (P : Law) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ P.secondAbove t - P.secondAbove s + 2*(t-s)*P.firstAbove s ∧
      P.secondAbove t - P.secondAbove s + 2*(t-s)*P.firstAbove s ≤ (t-s)^2 := by
  let f := fun x => residual t x ^ 2 - residual s x ^ 2 + 2*(t-s)*residual s x
  have h := P.residual_sq_integrable (hs.trans hst)
  have h' := P.residual_sq_integrable hs
  have hb := (P.residual_integrable hs).const_mul (2*(t-s))
  have he : (∫ x, f x ∂P.μ) = P.secondAbove t - P.secondAbove s + 2*(t-s)*P.firstAbove s := by
    unfold f
    have ha : Integrable (fun x => residual t x ^ 2 - residual s x ^ 2) P.μ := h.sub h'
    rw [integral_add ha hb,integral_sub h h',integral_const_mul,P.residual_integral_eq hs]
    rfl
  rw [← he]
  refine ⟨integral_nonneg (fun x => (step hst x).1),?_⟩
  simpa using integral_mono (show Integrable f P.μ from (h.sub h').add hb)
    (integrable_const ((t-s)^2)) (fun x => (step hst x).2)

end
end ZilberPink.Transport.Law
