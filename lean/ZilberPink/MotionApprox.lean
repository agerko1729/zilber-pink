import ZilberPink.MotionEstimator

/-!
# Approximation of each scalar datum with a controlled error
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

variable (s : Pair ι → ℝ) {x : ℂ} (hx : x ∉ range p)
include hx

theorem term_eq (a : Pair ι) :
    Real.exp (-s a) * factor p a x = Real.exp (-s a - 2*Real.log (penalty p a x)) := by
  have ha := zero_lt_one.trans_le (one_le_penalty p a hx)
  rw [factor_repr,Real.exp_sub,two_mul,Real.exp_add,Real.exp_log ha,pow_two,div_eq_mul_inv]

theorem estimate_close (a : Pair ι)
    (he : ∀ b, s a - s b ≤ 1 + Real.log (penalty p a x) + Real.log (penalty p b x)) :
    |estimate p s x - s a| ≤ (Fintype.card (Pair ι) + 3 : ℝ) * penalty p a x := by
  let C : ℝ := Fintype.card (Pair ι)
  let A := penalty p a x
  let B := -s a + 1 + Real.log A
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have ha : 1 ≤ A := one_le_penalty p a hx
  have ht (b) : Real.exp (-s b) * factor p b x ≤ Real.exp B := by
    rw [term_eq p s hx,Real.exp_le_exp]
    unfold B A
    linarith only [he b,Real.log_nonneg (one_le_penalty p b hx)]
  have hb : Real.exp (-cap s) ≤ Real.exp B := by
    rw [Real.exp_le_exp]
    unfold B
    linarith only [le_abs_self (s a),le_cap s a,Real.log_nonneg ha]
  have hu : kernel p s x ≤ (C+1)*Real.exp B := calc
    _ ≤ Real.exp B + ∑ _ : Pair ι, Real.exp B := add_le_add hb (Finset.sum_le_sum fun b _ => ht b)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,C]; ring
  have hl : Real.exp (-s a - 2*Real.log A) ≤ kernel p s x := by
    rw [← term_eq p s hx]
    apply le_trans _ (le_add_of_nonneg_left (Real.exp_pos _).le)
    exact Finset.single_le_sum (fun b _ => mul_nonneg (Real.exp_pos (-s b)).le (factor_nonneg p b x)) (Finset.mem_univ a)
  have hU := Real.log_le_log (kernel_pos p s x) hu
  have hL := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp] at hU
  rw [Real.log_exp] at hL
  unfold B at hU
  change |-Real.log (kernel p s x) - s a| ≤ (C+3)*A
  rw [abs_le]
  constructor <;> nlinarith only [ha,hc,hL,hU,Real.log_le_sub_one_of_pos (by linarith : 0 < C+1),
    Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ha),mul_le_mul_of_nonneg_left ha hc]

end
end ZilberPink.Energy.Motion
