import ZilberPink.RatioLogPerturb

/-!
# Bounds relating ordinary Taylor coefficients and normalized grid values
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

variable {w α β : ℂ} {L k m H : ℕ} {c : Grid L → ℤ}

theorem compare_coefficient (hw : Complex.exp w = 1) (hw' : 1 ≤ ‖w‖) (hu : ‖w‖ ≤ b m)
    (ha : Complex.exp (w*β) = α) (s r : ℕ) (hr : (r:ℝ) ≤ b m) :
    let D := ‖coefficient (shift (signal w β c) s) r‖
    let U := ‖table α β c s r‖
    D ≤ b (m*r)*U ∧ U ≤ b (m*r)*D := by
  have he := congrArg norm (signal_coefficient w β c hw s r)
  rw [ha,norm_mul,norm_mul,norm_pow,norm_inv,Complex.norm_natCast] at he
  have hfact : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hb : (r.factorial:ℝ) ≤ b (m*r) := by
    rw [b_mul]
    exact (show (r.factorial:ℝ) ≤ (r:ℝ)^r by exact_mod_cast Nat.factorial_le_pow r).trans
      (pow_le_pow_left₀ (by positivity) hr r)
  constructor
  · rw [he,b_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hfact)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hu _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [he,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hw')

theorem disk_signal (s : ℕ) (hs : 0 < s) (hL : (L:ℝ) ≤ b m) (hc : ∀ i, ‖(c i:ℂ)‖ ≤ b H)
    (hw : 16*‖w‖*(1+‖β‖) ≤ k*Real.log 2) : DiskBound (signal w β c) (16*s) (b (2*m+H+k*(s*L))) := by
  have hd := signal_bound w β c hc (by positivity : (0:ℝ) < 16*s) (b_pos H).le
  have hg : Real.exp (‖w‖*(L*(1+‖β‖))*(16*s)) ≤ b (k*(s*L)) := by
    rw [b,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ (s:ℝ)*L by positivity)]
  refine ⟨hd.pos,hd.analytic,fun z hz => (hd.bound z hz).trans ?_⟩
  rw [b_add,b_add,two_mul,b_add]
  have h := b_pos H
  have h' := b_pos m
  gcongr

end
end ZilberPink.RatioLog
