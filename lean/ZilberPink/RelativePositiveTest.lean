import ZilberPink.RectangleResidual

/-!
# Oriented excess at any real threshold and its reflection identity
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable (P : Law)

theorem identity_integrable : Integrable (fun x : ℝ => x) P.μ := by
  refine (P.residual_integrable (le_refl 0)).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun x => by simp [residual]

def excess (b : Bool) (s x : ℝ) := max ((if b then -x else x) - s) 0

theorem excess_integrable (b : Bool) (s : ℝ) : Integrable (excess b s) P.μ := by
  refine (P.identity_integrable.abs.add (integrable_const |s|)).mono' ?_ ?_
  · unfold excess; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  filter_upwards [] with x
  unfold excess
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  change max _ _ ≤ |x|+|s|
  refine max_le ?_ (by positivity)
  split_ifs <;> linarith only [le_abs_self x,neg_le_abs x,neg_le_abs s]

def mean := ∫ x : ℝ, x ∂P.μ

theorem test_reverse (s : ℝ) : P.test false s - P.test true (-s) = P.mean - s := by
  change (∫ x, excess false s x ∂P.μ) - (∫ x, excess true (-s) x ∂P.μ) = _
  rw [← integral_sub (P.excess_integrable _ _) (P.excess_integrable _ _)]
  have he (x : ℝ) : excess false s x - excess true (-s) x = x - s := by
    change max (x-s) 0 - max (-x- -s) 0 = _
    rcases le_total x s with h|h
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
    rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
  simp_rw [he]
  rw [integral_sub P.identity_integrable (integrable_const s)]
  simp [mean]

end
end ZilberPink.Transport.Law
