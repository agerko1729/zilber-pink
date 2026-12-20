import ZilberPink.CMDominantGap
import ZilberPink.CMIndexGalois

/-!
# The discriminant gap with different integral weights
-/

namespace ZilberPink.Legendre.CuspBalance

open Filter CM Delta Set
open scoped Topology
noncomputable section

def modulus (n : ℕ) := J (CM.principal n) + 768

theorem sqrt_scaled (d n : ℕ) : Real.sqrt (↑(d^2*n : ℕ)) = (d:ℝ)*Real.sqrt n := by
  rw [Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]

theorem weighted_gap {e m N : ℕ} (hN : 2 ≤ N) (hm : e^2*m ≤ N) {z : ℂ} (hz : z ∈ Points m)
    (hne : ¬ (e^2*m = N ∧ J z = J (CM.principal m))) :
    ((e:ℝ)*(2*z.im))^2 + 1 ≤ (N:ℝ) := by
  obtain ⟨a,b,c,h⟩ := hz
  have hs : (e:ℝ)*(2*(a:ℝ)*z.im) = Real.sqrt (↑(e^2*m : ℕ)) := by rw [sqrt_scaled,h.sqrt_eq]
  have he := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (e^2*m))
  rw [← hs] at he
  by_cases ha : a = 1
  · subst a
    obtain ⟨k,hk⟩ := h.exists_principal_shift
    have hj := modular_J.frac (trans k) h.upper
    rw [frac_trans,hk] at hj
    have hh : e^2*m < N := lt_of_le_of_ne hm (fun h' => hne ⟨h',hj.symm⟩)
    have hl : (↑(e^2*m) : ℝ) + 1 ≤ N := by exact_mod_cast hh
    simpa only [Int.cast_one,mul_one,← he] using hl
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast (show (2:ℤ) ≤ a by have := h.pos; omega)
  have hp := h.upper
  have hr : 2*((e:ℝ)*(2*z.im)) ≤ e*(2*(a:ℝ)*z.im) := by
    nlinarith only [mul_le_mul_of_nonneg_right ha' (show 0 ≤ (e:ℝ)*(2*z.im) by positivity)]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*((e:ℝ)*(2*z.im))) hr 2
  rw [he] at hh
  have ht : (2:ℝ) ≤ N := by exact_mod_cast hN
  nlinarith only [hh,ht,show (↑(e^2*m):ℝ) ≤ N from Nat.cast_le.mpr hm]

def scale (e n : ℕ) := Real.exp (Real.pi / e * Real.sqrt n)

theorem scale_pow {e : ℕ} (he : 0 < e) (n : ℕ) : scale e n ^ e = Real.exp (Real.pi * Real.sqrt n) := by
  rw [scale,← Real.exp_nat_mul]
  congr 1
  field_simp

theorem scaled_exp (d n : ℕ) : Real.exp (Real.pi * Real.sqrt (↑(d^2*n : ℕ))) = Real.exp (Real.pi * Real.sqrt n)^d := by
  rw [sqrt_scaled,← Real.exp_nat_mul,mul_left_comm]

theorem scale_large {e : ℕ} (he : 0 < e) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * n < scale e n := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (Real.pi / e) (by positivity)).comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have ht : Tendsto (fun n : ℕ => C * (n:ℝ) / scale e n) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.rpow_two,Real.sq_sqrt,scale,Real.exp_neg,div_eq_mul_inv,mul_assoc]
      using hh.const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact (div_lt_one (Real.exp_pos _)).mp hn

theorem power_error {d e : ℕ} (he : 0 < e) {t C u v : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ 2*t^e) (hv' : v ≤ 2*t^e) (hC : 0 ≤ C) (h : u ≤ v+C) :
    u^d - v^d ≤ (C*d*2^(d-1))*t^(e*d-1) := by
  by_cases huv : u ≤ v
  · exact (sub_nonpos.mpr (pow_le_pow_left₀ hu huv d)).trans (by positivity)
  have hd : |u-v| ≤ C := by rw [abs_of_nonneg (by linarith)]; linarith
  have hm : max |u| |v| ≤ 2*t^e := by rw [abs_of_nonneg hu,abs_of_nonneg hv]; exact max_le hu' hv'
  calc
    _ ≤ |u^d-v^d| := le_abs_self _
    _ ≤ |u-v| * d * max |u| |v| ^ (d-1) := abs_pow_sub_pow_le u v d
    _ ≤ C*d*(2*t^e)^(d-1) := by gcongr
    _ = (C*d*2^(d-1))*t^(e*(d-1)) := by rw [mul_pow,pow_mul]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_right₀ ht
      rw [Nat.mul_sub_left_distrib,mul_one]
      omega

end
end ZilberPink.Legendre.CuspBalance
