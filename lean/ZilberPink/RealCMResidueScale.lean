import ZilberPink.RealCMScale
import ZilberPink.RealCMObliqueGap

/-!
# The inverse principal modulus is negligible at the logarithm scale
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open CuspGeneral CuspBalance RatioLog Precision

theorem large_modulus : ∀ᶠ n : ℕ in atTop, Real.exp (Real.sqrt n) ≤ ‖modulus n‖ := by
  obtain ⟨C,hC,_,hc⟩ := CuspGeneral.estimate
  have ht : Tendsto (fun n : ℕ => Real.exp (Real.sqrt n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hc,ht.eventually (eventually_ge_atTop (C+2))] with n hn he
  have hh : Real.exp (Real.sqrt n)^2 ≤ Real.exp (Real.pi*Real.sqrt n) := by
    rw [pow_two,←Real.exp_add,Real.exp_le_exp]
    nlinarith only [Real.pi_gt_three,Real.sqrt_nonneg (n:ℝ)]
  nlinarith only [hh,he,hC,(abs_le.mp hn).1]

theorem modulus_pos : ∀ᶠ n : ℕ in atTop, 0 < ‖modulus n‖ :=
  large_modulus.mono fun _ h => (Real.exp_pos _).trans_le h

variable {L : Ultrafilter ℕ} {m : ℕ → ℕ} (hm : Tendsto m (L : Filter ℕ) atTop)
local notation "D" => cuspScale hm

def scaleAt (n : ℕ) : ℂ := (‖modulus n‖⁻¹:ℝ)

theorem norm_scaleAt (n : ℕ) : ‖scaleAt n‖ = ‖modulus n‖⁻¹ :=
  (Complex.norm_real _).trans (Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)))

include hm in
theorem negligible_scale : Negligible L (width ∘ m) 12 (scaleAt ∘ m) := by
  apply (negligible_exp hm).of_norm_le
  filter_upwards [hm.eventually large_modulus] with n hn
  rw [Function.comp_apply,norm_scaleAt,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hn

def factor : (D).R := ⟨scaleAt ∘ m,(negligible_scale hm).moderate⟩

theorem reduce_factor : (D).reduce (factor hm) = 0 := ((D).reduce_zero _).mpr (negligible_scale hm)

def normalized (m : ℕ → ℕ) (y : ℕ → ℂ) (n : ℕ) := scaleAt (m n) * jInvariant (y n)

def InRange (m : ℕ → ℕ) (y : ℕ → ℂ) : Prop :=
  ∀ n, y n ∈ exceptional ∧ discIndex (y n) ≤ m n

variable {y : ℕ → ℂ}

include hm in
theorem InRange.moderate (hy : InRange m y) : Moderate L (width ∘ m) 12 (normalized m y) := by
  apply (moderate_one _ _ _).of_norm_le
  filter_upwards [hm.eventually dominant_size,hm.eventually modulus_pos] with n hn hp
  rw [normalized,norm_mul,norm_scaleAt,norm_one,inv_mul_le_iff₀ hp,mul_one]
  exact hn _ (hy n).1 (hy n).2

def sample (hy : InRange m y) : (D).R := ⟨normalized m y,hy.moderate hm⟩
end
end ZilberPink.Legendre.RealCM
