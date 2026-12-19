import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Upper and lower polynomial bounds outside small disks
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Equation
variable {L H : ℝ} (hL : 0 ≤ L) (d : ℕ) (p : Polynomial ℂ) (z : ℂ)

include hL in
theorem eval_upper (hd : p.natDegree ≤ d) (h : ∀ i, ‖p.coeff i‖ ≤ Real.exp H) (hz : ‖z‖ ≤ Real.exp L) :
    ‖p.eval z‖ ≤ Real.exp (H + d*(1+L)) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd),show H+(d:ℝ)*(1+L) = (d:ℝ)+(H+d*L) by ring,Real.exp_add]
  calc
    _ ≤ ∑ i ∈ Finset.range (d+1), Real.exp (H+d*L) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul,norm_pow,Real.exp_add,Real.exp_nat_mul]
      have hp : ‖z‖^i ≤ (Real.exp L)^d := (pow_le_pow_left₀ (norm_nonneg z) hz i).trans
        (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hL) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      exact mul_le_mul (h i) hp (by positivity) (by positivity)
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)

include hL in
theorem eval_lower (hd : p.natDegree ≤ d) (h : Real.exp (-H) ≤ ‖p.leadingCoeff‖)
    (hz : ∀ a ∈ p.roots, Real.exp (-L) ≤ dist z a) :
    Real.exp (-(H + d*L)) ≤ ‖p.eval z‖ := by
  have he (s : Multiset ℂ) (hs : ∀ a ∈ s, Real.exp (-L) ≤ dist z a) :
      Real.exp (-L)^s.card ≤ ‖(s.map (z - ·)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul]
      exact mul_le_mul (by simpa only [dist_eq_norm] using hs a (by simp))
        (ih fun b hb => hs b (by simp [hb])) (by positivity) (norm_nonneg _)
  have hh := (IsAlgClosed.splits p).natDegree_eq_card_roots
  have h₁ := he p.roots hz
  rw [← hh,← Real.exp_nat_mul] at h₁
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots,norm_mul,show -(H + (d:ℝ)*L) = -H + (d:ℝ)*(-L) by ring,Real.exp_add]
  refine mul_le_mul h ((Real.exp_le_exp.mpr ?_).trans h₁) (by positivity) (norm_nonneg _)
  exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hd) (neg_nonpos.mpr hL)

end Equation

end
end ZilberPink.Energy.Characters
