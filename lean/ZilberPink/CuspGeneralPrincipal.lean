import ZilberPink.CuspGeneralExp

/-!
# Relative separation from a nonunit oblique factor
-/

namespace ZilberPink.Legendre.CuspGeneral

open Filter CM Delta Set CuspBalance CuspBranches RatioLog
open scoped Topology
noncomputable section

open UpperHalfPlane ModularGroup

theorem principal_gap {d e : ℕ} (hd : 0 < d) (he : 0 < e) {U : ℝ}
    (hU : 0 < U) (hne : U ≠ 1) (halg : IsAlgebraic ℚ (U:ℂ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ z ∈ Points m,
      max (‖modulus n‖^d) (‖J z+768‖^e) ≤ K*rate n * |‖modulus n‖^d - U*‖J z+768‖^e| := by
  let v := Real.exp (Real.log U/e)
  have hv : 0 < v := Real.exp_pos _
  have hv' : v^e = U := by
    unfold v
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne'),Real.exp_log hU]
  obtain ⟨D,hD,hfd,hpr⟩ := estimate
  let E := max D (v*D)
  have hE : 0 ≤ E := hD.trans (le_max_left ..)
  let k := max 1 U⁻¹
  have hk : 1 ≤ k := le_max_left ..
  refine ⟨8*k,by positivity,?_⟩
  filter_upwards [hpr,scale_gain he (8*(loss E d + loss E e)) 1,scale_gain he E 0,exp_order d e hU hne halg]
    with n hx ha hb ho m hm z hz
  let w : ℍ := ⟨z,points_upper hz⟩
  obtain ⟨g,hg⟩ := exists_smul_mem_fd w
  let u := g • w
  have hj : J u = J z := modular_J.action g w
  have hu : (u:ℂ) ∈ Points m := by rw [show (u:ℂ) = frac g z from (frac_smul g w).symm]; exact points_frac hz g
  rw [← hj]
  let X := Real.exp (Real.pi*Real.sqrt n)
  let Y := v*Real.exp (2*Real.pi*u.im)
  have hY : 0 < Y := mul_pos hv (Real.exp_pos _)
  obtain ⟨t,ht,heq⟩ := scale_eq hd he n (Real.log Y / Real.pi)
  rw [mul_div_cancel₀ _ Real.pi_ne_zero,Real.exp_log hY] at heq
  have h₁ : 1 ≤ t := (Real.one_le_exp (by positivity)).trans ht
  rw [pow_zero,mul_one] at hb
  rw [pow_one] at ha
  have h₂ : E ≤ t := hb.le.trans ht
  have h₃ : 4*(2*rate n)*(loss E d + loss E e) ≤ t := by linarith only [ha,ht]
  have hy : |v*‖J u+768‖ - Y| ≤ E := by
    unfold Y
    rw [← mul_sub,abs_mul,abs_of_pos hv]
    exact (mul_le_mul_of_nonneg_left (hfd u hg) hv.le).trans (le_max_right ..)
  have hh : max (X^d) (Y^e) ≤ 2*rate n*|X^d-Y^e| := by
    unfold Y
    rw [mul_pow,hv']
    exact ho m hm u hu hg
  have hp := power_gap hd he h₁ hE h₂ (norm_nonneg _) (show 0 ≤ v*‖J u+768‖ by positivity)
    (Real.exp_pos _).le hY.le (hx.trans (le_max_left ..)) hy heq (by linarith [rate_one n]) hh h₃
  rw [mul_pow,hv'] at hp
  have hr := mul_le_mul_of_nonneg_left hp (zero_le_one.trans hk)
  have hA := (le_mul_of_one_le_left (show 0 ≤ ‖modulus n‖^d by positivity) hk).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ (U*‖J u+768‖^e)) (zero_le_one.trans hk))
  have hB : ‖J u+768‖^e ≤ k * max (‖modulus n‖^d) (U*‖J u+768‖^e) := calc
    _ = U⁻¹*(U*‖J u+768‖^e) := by rw [← mul_assoc,inv_mul_cancel₀ hU.ne',one_mul]
    _ ≤ _ := mul_le_mul (le_max_right ..) (le_max_right ..) (by positivity) (zero_le_one.trans hk)
  refine (max_le hA hB).trans (hr.trans_eq ?_)
  ring

end
end ZilberPink.Legendre.CuspGeneral
