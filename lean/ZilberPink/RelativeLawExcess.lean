import ZilberPink.RelativeLawClip

/-!
# Quantitative truncation error for arbitrary directed tests
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

theorem excess_continuous (b : Bool) (s : ℝ) : Continuous (excess b s) := by
  unfold excess
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem excess_nonneg (b : Bool) (s x : ℝ) : 0 ≤ excess b s x := le_max_right _ _

def observe (P : Law) (b : Bool) (s r : ℝ) := ∫ x, min (excess b s x) (r+|s|) ∂P.μ

theorem observe_estimate (P : Law) (b : Bool) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ P.test b s - P.observe b s r ∧ P.test b s - P.observe b s r ≤ P.second/r := by
  have hi := P.excess_integrable b s
  have hj : Integrable (fun x => min (excess b s x) (r+|s|)) P.μ :=
    clip_int (excess_continuous b s) (excess_nonneg b s) P.pm (by positivity)
  change 0 ≤ (∫ x, excess b s x ∂P.μ) - _ ∧ (∫ x, excess b s x ∂P.μ) - _ ≤ _
  unfold observe second
  refine ⟨sub_nonneg.mpr (integral_mono hj hi fun _ => min_le_left _ _),?_⟩
  rw [← integral_sub hi hj,← integral_div]
  apply integral_mono (hi.sub hj) (P.sq_integrable.div_const r)
  intro x
  change excess b s x - min (excess b s x) (r+|s|) ≤ x^2/r
  rcases le_total (excess b s x) (r+|s|) with h|h
  · rw [min_eq_left h,sub_self]; positivity
  rw [min_eq_right h]
  have hu : excess b s x ≤ |x|+|s| := by
    refine max_le ?_ (by positivity)
    split_ifs <;> linarith only [le_abs_self x,neg_le_abs x,neg_le_abs s]
  refine (show excess b s x - (r+|s|) ≤ |x| by linarith).trans ((le_div_iff₀ hr).mpr ?_)
  have he := mul_le_mul_of_nonneg_left (show r ≤ |x| by linarith) (abs_nonneg x)
  linarith only [he,sq_abs x]

end
end ZilberPink.Transport.Law
