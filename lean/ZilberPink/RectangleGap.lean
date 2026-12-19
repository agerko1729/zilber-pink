import ZilberPink.RectangleTailCancel

/-!
# Comparison of truncated moments by the first absolute moment
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable (P Q R : Law)

def Through : Prop := SplitTest P Q R ∧ SplitTest Q P R

theorem truncated_gap (h : SplitTest P Q R) {s : ℝ} (hs : 0 ≤ s) :
    (P.second - P.secondAbove s) - (Q.second - Q.secondAbove s) ≤ 2*s*R.firstAbove 0 := by
  let f (t : ℝ) := P.secondAbove t - Q.secondAbove t + 2*t*R.firstAbove 0
  have hf : ∀ t u : ℝ, 0 ≤ t → t ≤ u → f t ≤ f u := by
    apply monotone_threshold
    intro t u ht hu
    have hP := (P.secondAbove_step ht hu).1
    have hQ := (Q.secondAbove_step ht hu).2
    have he := h t 0 ht le_rfl
    rw [add_zero] at he
    have h' := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)
    unfold f
    linarith only [hP,hQ,h']
  have he := hf 0 s le_rfl hs
  unfold f at he
  rw [secondAbove_zero,secondAbove_zero] at he
  linarith only [he]

/-- In the difference of second moments, control at bounded thresholds is
    in terms of the first moment of the motion, and control on the tails is
    in terms of a separate law for the two reference states. -/
theorem anchored_gap (P' Q' S : Law) (hp : Through P P' S) (hq : Through Q Q' S)
    (h₁ : Through P Q R) (h₂ : Through P' Q' R)
    {a b s C : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) (hs : 0 ≤ s)
    (hP : P.second ≤ C) (hP' : P'.second ≤ C) (hQ : Q.second ≤ C) (hQ' : Q'.second ≤ C) :
    |(P.second-Q.second)-(P'.second-Q'.second)| ≤
      4*s*S.firstAbove 0 + 2*(b/a*C + R.quadraticTail (b*s)/b) := by
  have bound (A B : Law) (h : SplitTest A B R) (hB : B.second ≤ C) :
      A.secondAbove s-B.secondAbove s ≤ b/a*C + R.quadraticTail (b*s)/b :=
    (tail_gap A B R h hs ha hb hab).trans (by gcongr)
  rw [abs_le]
  constructor
  · linarith only [truncated_gap P' P S hp.2 hs,truncated_gap Q Q' S hq.1 hs,
      bound Q P h₁.2 hP,bound P' Q' h₂.1 hQ']
  · linarith only [truncated_gap P P' S hp.1 hs,truncated_gap Q' Q S hq.2 hs,
      bound P Q h₁.1 hQ,bound Q' P' h₂.2 hP']

end
end ZilberPink.Transport.Law
