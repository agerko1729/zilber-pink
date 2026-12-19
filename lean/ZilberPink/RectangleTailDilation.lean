import ZilberPink.RectangleSubdivision

/-!
# Integrating the subadditivity of the two oriented tail tests
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable (P Q R : Law)

theorem scaled_step {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (ht : s ≤ t) :
    P.secondAbove (a*t)/a - P.secondAbove (a*s)/a + 2*(t-s)*P.firstAbove (a*s) ≤ a*(t-s)^2 := by
  have he := (P.secondAbove_step (mul_nonneg ha.le hs) (mul_le_mul_of_nonneg_left ht ha.le)).2
  rw [← sub_div]
  apply le_sub_iff_add_le.mp
  apply (div_le_iff₀ ha).mpr
  linarith only [he]

/-- Subadditivity at a split threshold, for the sum of the two oriented tests. -/
def SplitTest : Prop := ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P.firstAbove (s+t) ≤ Q.firstAbove s + R.firstAbove t

theorem SplitTest.secondAbove (h : SplitTest P Q R) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s)
    (hab : a+b = 1) :
    P.secondAbove s ≤ Q.secondAbove (a*s)/a + R.secondAbove (b*s)/b := by
  let f (z : ℝ) := P.secondAbove z - Q.secondAbove (a*z)/a - R.secondAbove (b*z)/b
  have hm : ∀ t u : ℝ, 0 ≤ t → t ≤ u → f t ≤ f u := by
    apply monotone_threshold
    intro t u ht hu
    have hP := (P.secondAbove_step ht hu).1
    have hQ := Q.scaled_step ha ht hu
    have hR := R.scaled_step hb ht hu
    have he := h _ _ (mul_nonneg ha.le ht) (mul_nonneg hb.le ht)
    rw [← add_mul,hab,one_mul] at he
    have hh := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)
    have h' : a*(u-t)^2+b*(u-t)^2 = (u-t)^2 := by rw [← add_mul,hab,one_mul]
    unfold f
    linarith only [hP,hQ,hR,hh,h']
  have hl : Tendsto f atTop (𝓝 0) := by
    have hq := (Q.secondAbove_zero_limit.comp (tendsto_id.const_mul_atTop ha)).div_const a
    have hr := (R.secondAbove_zero_limit.comp (tendsto_id.const_mul_atTop hb)).div_const b
    simpa only [zero_div,sub_zero,Function.comp_apply,id_eq] using (P.secondAbove_zero_limit.sub hq).sub hr
  have he := ge_of_tendsto hl ((eventually_ge_atTop s).mono fun t ht => hm s t hs ht)
  unfold f at he
  linarith only [he]

end
end ZilberPink.Transport.Law
