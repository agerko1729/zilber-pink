import ZilberPink.RiemannCoverIsometry

/-!
# Weighted square norms on a complex plane atlas
-/

namespace ZilberPink.RiemannCover.WeightedPlane

open Function Set Filter MeasureTheory Energy
open scoped Topology
noncomputable section

def h (z : ℂ) : ℝ := 1 + ‖z‖^2

theorem one_le_h (z : ℂ) : 1 ≤ h z := le_add_of_nonneg_right (sq_nonneg _)
theorem h_pos (z : ℂ) : 0 < h z := zero_lt_one.trans_le (one_le_h z)
theorem h_ne (z : ℂ) : h z ≠ 0 := (h_pos z).ne'
theorem h_complex (z : ℂ) : (h z : ℂ) = 1 + star z * z := by
  rw [Complex.star_def,Complex.conj_mul']
  simp [h]

theorem continuous_h : Continuous h := continuous_const.add (continuous_norm.pow 2)

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω}

theorem field_h (n : ℕ) : Field A (fun z => (h (A.proj z) : ℂ)^n) := by
  simp_rw [h_complex]
  exact fun x => (((Field.const 1).add ((Field.proj A).star.mul (Field.proj A))) x).pow n

variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

def lift (n : ℕ) : tests A →ₗ[ℂ] Lp ℂ 2 A.area := (lp A).comp (times (field_h n))

theorem integrable_sq {f : Ω → ℂ} {g : Ω → ℝ} (hf : Continuous f) (hk : HasCompactSupport f)
    (hg : Continuous g) : Integrable (fun x => g x * ‖f x‖^2) A.area := by
  letI := A.euclidean_area.locallyFinite
  apply (hg.mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
  have hc : HasCompactSupport (fun x => ‖f x‖^2) := hk.comp_left (g := fun z => ‖z‖^2) (by simp)
  exact hc.mul_left

theorem norm_lp_sq (f : tests A) : ‖lp A f‖^2 = ∫ x, ‖f.val x‖^2 ∂A.area := by
  apply Complex.ofReal_injective
  calc
    _ = inner ℂ (lp A f) (lp A f) := by rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
    _ = ∫ x, (↑(‖f.val x‖^2) : ℂ) ∂A.area := by
      rw [inner_lp]
      exact integral_congr_ae (.of_forall fun x => by simp [Complex.conj_mul'])
    _ = _ := integral_ofReal

theorem norm_lift_sq (n : ℕ) (f : tests A) :
    ‖lift n f‖^2 = ∫ x, h (A.proj x)^(2*n) * ‖f.val x‖^2 ∂A.area := by
  change ‖lp A (times (field_h n) f)‖^2 = _
  rw [norm_lp_sq]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change ‖(h (A.proj x) : ℂ)^n * f.val x‖^2 = _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h_pos _),mul_pow,← pow_mul,mul_comm n]

theorem norm_lp_le_lift (n : ℕ) (f : tests A) : ‖lp A f‖ ≤ ‖lift n f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_lp_sq,norm_lift_sq]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_sq f.property.1.continuous f.property.2 ((continuous_h.comp A.cont).pow _))
  exact .of_forall fun _ => le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_le_h _))

end
end ZilberPink.RiemannCover.WeightedPlane
