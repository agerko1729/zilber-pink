import ZilberPink.RatioLogCell
import ZilberPink.RatioLogDisks

/-!
# The entire function realizing the exact logarithmic grid
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

variable {L : ℕ} (w β : ℂ) (c : Grid L → ℤ)

def signal (z : ℂ) := ∑ i, (c i:ℂ)*Complex.exp ((w*freq β i)*z)

theorem analytic_signal (z : ℂ) : AnalyticAt ℂ (signal w β c) z :=
  Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp

private theorem iterate (s : ℂ) (r : ℕ) :
    iteratedDeriv r (shift (signal w β c) s) = fun z =>
      ∑ i, ((c i:ℂ)*(w*freq β i)^r)*Complex.exp ((w*freq β i)*(s+z)) := by
  induction r with
  | zero =>
    rw [iteratedDeriv_zero]
    ext z
    simp [shift,signal]
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    apply HasDerivAt.deriv
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hh := (((((hasDerivAt_id z).const_add s).const_mul (w*freq β i)).cexp).const_mul
      ((c i:ℂ)*(w*freq β i)^r))
    simpa only [id_eq,pow_succ,one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using hh

theorem node_exp (hw : Complex.exp w = 1) (s : ℕ) (i : Grid L) :
    Complex.exp ((w*freq β i)*s) = (Complex.exp (w*β))^(s*i.2.val) := by
  rw [show w*freq β i*s = (↑(s*i.1.val):ℂ)*w + (↑(s*i.2.val):ℂ)*(w*β) by
    unfold freq; push_cast; ring,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_nat_mul,hw,one_pow,one_mul]

theorem signal_coefficient (hw : Complex.exp w = 1) (s r : ℕ) :
    coefficient (shift (signal w β c) s) r =
      ((r.factorial:ℂ)⁻¹*w^r)*table (Complex.exp (w*β)) β c s r := by
  rw [coefficient,iterate,smul_eq_mul,table,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_zero,node_exp w β hw,cell,mul_pow]
  ring

theorem freq_bound (i : Grid L) : ‖freq β i‖ ≤ L*(1+‖β‖) := by
  unfold freq
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_natCast,Complex.norm_natCast,mul_add,mul_one]
  exact add_le_add (Nat.cast_le.mpr i.1.isLt.le) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.2.isLt.le) (by positivity))

theorem signal_bound {H R : ℝ} (hc : ∀ i, ‖(c i:ℂ)‖ ≤ H) (hR : 0 < R) (hH : 0 ≤ H) :
    DiskBound (signal w β c) R (((L:ℝ)*L)*H*Real.exp (‖w‖*(L*(1+‖β‖))*R)) := by
  refine ⟨hR,fun z _ => analytic_signal w β c z,fun z hz => ?_⟩
  have he (i : Grid L) : ‖Complex.exp ((w*freq β i)*z)‖ ≤ Real.exp (‖w‖*(L*(1+‖β‖))*R) := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_mul]
    gcongr
    exact freq_bound β i
  calc
    _ ≤ ∑ i, ‖(c i:ℂ)*Complex.exp ((w*freq β i)*z)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Grid L, H*Real.exp (‖w‖*(L*(1+‖β‖))*R) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hc i) (he i) (by positivity) hH
    _ = _ := by simp [Grid,mul_assoc]

end
end ZilberPink.RatioLog
