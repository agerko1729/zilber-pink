import ZilberPink.CMDominantGrowth

/-!
# Logarithmic size of the principal singular modulus
-/

namespace ZilberPink.Legendre.Delta

open Filter CM
open scoped Topology
noncomputable section

theorem principal_log_lower (v : ℂ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ m : ℕ, Real.sqrt m ≤ A + Real.log (max 1 ‖J (principal m) + v‖) := by
  let q := fun m => Q 1 (principal m)^2
  have hq : Tendsto q atTop (𝓝 0) := by simpa [q] using ((Q_limit Nat.zero_lt_one).comp tendsto_principal_cusp).pow 2
  have hj : Tendsto (fun m => q m * J (principal m)) atTop (𝓝 1) :=
    (generator Nat.zero_lt_one).leading.limit.comp tendsto_principal_cusp
  have h : Tendsto (fun m => ‖q m‖ * ‖J (principal m) + v‖) atTop (𝓝 1) := by
    simpa only [← mul_add,zero_mul,add_zero,norm_one,norm_mul] using (hj.add (hq.mul_const v)).norm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (lt_mem_nhds (show Real.exp (-1) < 1 by simp)))
  let A := 1 + Real.sqrt N
  have ha : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  refine ⟨A,ha,fun m => ?_⟩
  let r := max 1 ‖J (principal m) + v‖
  have hr : 1 ≤ r := le_max_left _ _
  rcases le_total m N with hm | hm
  · exact (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (Real.log_nonneg hr)))
  have he : Real.exp (-1) ≤ Real.exp (-Real.pi * Real.sqrt m) * r := by
    rw [← norm_principal]
    exact (hN m hm).le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
  have hh := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_mul (Real.exp_ne_zero _) (zero_lt_one.trans_le hr).ne',Real.log_exp,Real.log_exp] at hh
  change Real.sqrt m ≤ A + Real.log r
  have hp := le_mul_of_one_le_left (Real.sqrt_nonneg (m:ℝ)) (show 1 ≤ Real.pi by linarith [Real.two_le_pi])
  linarith only [hh,hp,ha]

end
end ZilberPink.Legendre.Delta
