import ZilberPink.ABMLift

/-!
# Logarithmic coordinates in the punctured polydisk

We take the period in the real direction to be twice pi.
The smaller polydisk corresponds to imaginary parts at
least one. A principal logarithm gives pointwise choices
in a fixed strip.
-/

namespace ZilberPink.Coordinates.HalfplaneProduct

open Metric
noncomputable section

variable {k : ℕ}

def disk (z : Vec k) : Vec k := fun i => Complex.exp (Complex.I * z i)

theorem analytic_disk (z : Vec k) : AnalyticAt ℂ disk z :=
  analyticAt_pi_iff.mpr fun i => analyticAt_cexp.comp
    (analyticAt_const.fun_mul (analyticAt_pi_iff.mp analyticAt_id i))

theorem disk_ne (z : Vec k) (i : Fin k) : disk z i ≠ 0 := Complex.exp_ne_zero _

theorem norm_disk (z : Vec k) (i : Fin k) : ‖disk z i‖ = Real.exp (-(z i).im) := by
  simp [disk,Complex.norm_exp,Complex.mul_re]

theorem disk_mem {z : Vec k} (h : z ∈ upper k) : disk z ∈ ball 0 1 := by
  rw [mem_ball_zero_iff,pi_norm_lt_iff zero_lt_one]
  intro i
  rw [norm_disk,Real.exp_lt_one_iff]
  exact neg_neg_of_pos (h i)

theorem disk_small {z : Vec k} (h : ∀ i, 1 ≤ (z i).im) :
    disk z ∈ closedBall 0 (Real.exp (-1)) := by
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  intro i
  rw [norm_disk,Real.exp_le_exp]
  exact neg_le_neg (h i)

theorem exists_logarithm {w : Vec k} (h : w ∈ closedBall 0 (Real.exp (-1))) (hn : ∀ i, w i ≠ 0) :
    ∃ z, disk z = w ∧ (∀ i, 1 ≤ (z i).im) ∧ ∀ i, |(z i).re| ≤ Real.pi := by
  let z := fun i => -(Complex.I * Complex.log (w i))
  have he : disk z = w := by
    funext i
    rw [disk,show z i = -(Complex.I * Complex.log (w i)) from rfl,mul_neg,
      ← mul_assoc,Complex.I_mul_I,neg_one_mul,neg_neg,Complex.exp_log (hn i)]
  refine ⟨z,he,fun i => ?_,fun i => ?_⟩
  · have ht := (norm_le_pi_norm w i).trans (mem_closedBall_zero_iff.mp h)
    rw [← he,norm_disk,Real.exp_le_exp,neg_le_neg_iff] at ht
    exact ht
  · simpa [z,Complex.mul_re,Complex.log_im] using Complex.abs_arg_le_pi (w i)

theorem zero_coordinate {w : Vec k} (i : Fin k) (h : w ∈ closedBall 0 (Real.exp (-1))) :
    Function.update w i 0 ∈ closedBall 0 (Real.exp (-1)) ∧
      dist w (Function.update w i 0) ≤ ‖w i‖ := by
  constructor
  · rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (Real.exp_pos _).le] at h ⊢
    intro j
    by_cases hj : j = i
    · subst j
      simp [le_of_lt (Real.exp_pos _)]
    · rw [Function.update_of_ne hj]
      exact h j
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hj]

end
end ZilberPink.Coordinates.HalfplaneProduct
