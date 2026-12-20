import ZilberPink.RatioLogRate
import ZilberPink.RealScaleRing

/-!
# The cusp approximation error beats every power of the logarithm rate
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open RatioLog CauchyJet Precision

private theorem width_small' (B : ℝ) : ∀ᶠ n : ℕ in atTop, B*(width n:ℝ)^13 < Real.sqrt n := by
  filter_upwards [eventually_ge_atTop 2,log_top.eventually (power_large (B^2*6^26) 26)] with n hn hh
  have hp : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hw : (width n:ℝ) ≤ 6*(Nat.log 2 n:ℝ) := by
    exact_mod_cast (show width n ≤ 6*Nat.log 2 n by unfold width; omega)
  have hb : b (Nat.log 2 n) ≤ (n:ℝ) := by
    unfold b
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h : (B*(width n:ℝ)^13)^2 < (n:ℝ) := calc
    _ = B^2*(width n:ℝ)^26 := by ring
    _ ≤ B^2*(6*(Nat.log 2 n:ℝ))^26 := by gcongr
    _ = B^2*6^26*(Nat.log 2 n:ℝ)^26 := by ring
    _ < _ := hh.trans_le hb
  exact (le_abs_self _).trans_lt ((sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [sq_abs,Real.sq_sqrt (by positivity)]; exact h))

theorem rate_le_exp (n : ℕ) : rate n ≤ Real.exp ((width n:ℝ)^12) := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h (width n^12)
  rwa [←Real.exp_nat_mul,mul_one,Nat.cast_pow] at he

def cuspScale {L : Ultrafilter ℕ} {m : ℕ → ℕ} (hm : Tendsto m (L : Filter ℕ) atTop) : RealScale.Data :=
  ⟨L,width ∘ m,12,by norm_num,width_top.comp hm⟩

variable {L : Ultrafilter ℕ} {m : ℕ → ℕ} (hm : Tendsto m (L : Filter ℕ) atTop)

include hm in
theorem moderate_rate : Moderate L (width ∘ m) 12 (fun n => (rate (m n):ℂ)) := by
  intro r hr
  filter_upwards [(width_top.comp hm).eventually (eventually_ge_atTop 1)] with n hn
  rw [Complex.norm_real,Real.norm_of_nonneg (rate_pos _).le]
  refine (rate_le_exp _).trans (Real.exp_le_exp.mpr ?_)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hr.le

include hm in
theorem negligible_exp : Negligible L (width ∘ m) 12 (fun n => (Real.exp (-Real.sqrt (m n)):ℂ)) := by
  refine ⟨13,by norm_num,?_⟩
  filter_upwards [hm.eventually (width_small' 1)] with n hn
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp,neg_le_neg_iff]
  rw [one_mul] at hn
  simpa only [Function.comp_apply,Real.rpow_ofNat] using hn.le
end
end ZilberPink.Legendre.RealCM
