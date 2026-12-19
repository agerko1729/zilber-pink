import ZilberPink.CMSubstitution
import ZilberPink.CMClassPoints
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential growth of the value at the principal form
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

private theorem im_principal (m : ℕ) : (principal m).im = Real.sqrt m / 2 := by
  simp [CM.principal]

private theorem sqrt_top : Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_principal_cusp : Tendsto CM.principal atTop cusp := by
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def,im_principal,div_eq_mul_inv] using
    sqrt_top.atTop_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)

theorem norm_principal (m : ℕ) : ‖Q 1 (principal m)^2‖ = Real.exp (-Real.pi * Real.sqrt m) := by
  rw [Q,← Complex.exp_nat_mul,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im,im_principal]
  ring

theorem principal_small (k : ℕ) :
    Tendsto (fun m : ℕ => (m : ℝ)^k * ‖Q 1 (principal m)^2‖) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (↑(2*k : ℕ)) Real.pi Real.pi_pos).comp sqrt_top
  refine h.congr' (.of_forall fun m => ?_)
  dsimp only [Function.comp_apply]
  rw [Real.rpow_natCast,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _),norm_principal]

/-- No positive power bound in the discriminant can hold for the
principal value, even after translating by a fixed constant. -/
theorem principal_large (v : ℂ) (C : ℝ) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, C * (m : ℝ)^k < ‖J (principal m) + v‖ := by
  let q := fun m => Q 1 (principal m)^2
  have hq : Tendsto q atTop (𝓝 0) := by simpa [q] using ((Q_limit Nat.zero_lt_one).comp tendsto_principal_cusp).pow 2
  have hj : Tendsto (fun m => q m * J (principal m)) atTop (𝓝 1) :=
    (generator Nat.zero_lt_one).leading.limit.comp tendsto_principal_cusp
  have h : Tendsto (fun m => ‖q m‖ * ‖J (principal m) + v‖) atTop (𝓝 1) := by
    simpa only [← mul_add,zero_mul,add_zero,norm_one,norm_mul] using (hj.add (hq.mul_const v)).norm
  have hs : Tendsto (fun m : ℕ => ‖q m‖ * (C * (m : ℝ)^k)) atTop (𝓝 0) := by
    simpa only [q,mul_left_comm,mul_comm,mul_assoc,mul_zero,zero_mul] using (principal_small k).const_mul C
  filter_upwards [hs.eventually_lt h zero_lt_one] with m hm
  exact lt_of_mul_lt_mul_left hm (norm_nonneg _)

end Delta
end
end ZilberPink.Legendre
