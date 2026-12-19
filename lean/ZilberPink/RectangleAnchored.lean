import ZilberPink.RectangleGap

/-!
# Vanishing of the anchored difference under the ADC swap tail hypotheses
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable {I : Type*} {l : Filter I} {P Q P' Q' R S : I → Law}

/-- The comparison law R has uniformly small quadratic tails. Only the first
    absolute moment of the motion S needs to vanish. -/
theorem anchored_limit (ht : SmallTails l R) (hg : Tendsto (fun i => (S i).firstAbove 0) l (𝓝 0))
    (htri : ∀ᶠ i in l, Through (P i) (P' i) (S i) ∧ Through (Q i) (Q' i) (S i) ∧
      Through (P i) (Q i) (R i) ∧ Through (P' i) (Q' i) (R i))
    {C : ℝ} (hC : ∀ᶠ i in l, (P i).second ≤ C ∧ (P' i).second ≤ C ∧ (Q i).second ≤ C ∧ (Q' i).second ≤ C) :
    Tendsto (fun i => ((P i).second-(Q i).second)-((P' i).second-(Q' i).second)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε/(12*(|C|+1))
  have ht' : 0 < t := by unfold t; positivity
  let a := 1/(1+t)
  let b := t/(1+t)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a+b = 1 := by unfold a b; rw [← add_div,div_self (by positivity)]
  have he : b/a*C < ε/6 := by
    have hh : b/a = t := by unfold a b; field_simp
    rw [hh]
    have he' : t*(12*(|C|+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he',ht',hε,mul_le_mul_of_nonneg_left (le_abs_self C) ht'.le]
  obtain ⟨L,hL⟩ := ht (ε/6*b) (by positivity)
  let s := L/b
  have hs : 0 ≤ s := by unfold s; positivity
  have hsmall : ∀ᶠ i in l, 4*s*(S i).firstAbove 0 < ε/3 :=
    (hg.const_mul (4*s)).eventually (gt_mem_nhds (by simpa using (show 0 < ε/3 by positivity)))
  filter_upwards [htri,hC,hL,hsmall] with i hi hc hL' hsmall'
  rw [Real.dist_eq,sub_zero]
  refine (anchored_gap _ _ _ _ _ _ hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 ha hb hab hs
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).trans_lt ?_
  rw [show b*s = L from mul_div_cancel₀ _ hb.ne']
  linarith only [he,(div_lt_iff₀ hb).mpr hL',hsmall']

end
end ZilberPink.Transport.Law
