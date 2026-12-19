import ZilberPink.CMExplicitNome
import ZilberPink.CMExplicitProduct

/-!
# A bound for a small Legendre parameter at a principal j-value
-/

namespace ZilberPink.Legendre.Delta

open CM
noncomputable section

theorem norm_nome_index {m : ℕ} (hm : 7 ≤ m) :
    ‖nome (principal m)‖ * m ≤ 7/62 := by
  let a := Real.sqrt 7
  let b := Real.sqrt m
  have ha : a^2 = 7 := Real.sq_sqrt (by norm_num)
  have hb : b^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have hp : 4 ≤ Real.pi*a := by
    have ha' : 2 ≤ a := by nlinarith only [ha,show 0 ≤ a from Real.sqrt_nonneg _]
    linarith only [mul_le_mul Real.pi_gt_three.le ha' (by norm_num) Real.pi_pos.le]
  let t := Real.pi*(b-a)/4
  have ht : b ≤ a*Real.exp t := by
    have h₀ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (show 0 ≤ a from Real.sqrt_nonneg _)
    have h₁ := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hab)
    unfold t at h₀ ⊢
    linarith only [h₀,h₁]
  have h := pow_le_pow_left₀ (show 0 ≤ b from Real.sqrt_nonneg _) ht 2
  rw [mul_pow,ha,hb,pow_two,← Real.exp_add] at h
  have he : ‖nome (principal m)‖ * Real.exp (t+t) = ‖nome (principal 7)‖ := by
    rw [norm_nome_principal,norm_nome_principal,← Real.exp_neg,← Real.exp_neg,← Real.exp_add]
    congr 1
    unfold t a b
    push_cast
    ring
  calc
    _ ≤ ‖nome (principal m)‖ * (7*Real.exp (t+t)) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = 7*‖nome (principal 7)‖ := by rw [mul_left_comm,he]
    _ ≤ _ := by linarith only [norm_nome_seven (le_refl 7)]

theorem norm_parameter_small {u z : ℂ} (hz : 0 < z.im) (hq : ‖nome z‖ ≤ 1/62)
    (he : 16*u^2 = h z*(1-u)) : ‖u‖ ≤ 19*‖nome z‖ := by
  have ht : 16*‖u‖^2 ≤ 4270*‖nome z‖^2*(1+‖u‖) := by
    have hh := congrArg norm he
    rw [norm_mul,norm_mul,norm_pow,show ‖(16:ℂ)‖ = 16 by norm_num] at hh
    rw [hh]
    exact mul_le_mul (norm_h_bound hz hq) (by simpa only [norm_one] using norm_sub_le (1:ℂ) u)
      (norm_nonneg _) (by positivity)
  have hu : ‖u‖ ≤ 31/100 := by
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq 2)
      (by positivity : 0 ≤ 1+‖u‖)
    nlinarith only [ht,hb,sq_nonneg (‖u‖-31/100)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  linarith only [ht,mul_le_mul_of_nonneg_left hu (sq_nonneg ‖nome z‖),sq_nonneg ‖nome z‖]

end
end ZilberPink.Legendre.Delta
