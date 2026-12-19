import ZilberPink.ZEData
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An angular parameter for changing sheets

On the upper and lower overlap sectors the parameter
is respectively zero and one. Its derivative bound on
the unit circle extends by homogeneity to all radii.
-/

namespace ZilberPink.Energy.Hermitian.EndAngle

open Set Metric

noncomputable def value (z : ℂ) := Real.smoothTransition (1 / 2 - z.im / ‖z‖)

theorem bounds (z : ℂ) : value z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ 1 value z :=
  Real.smoothTransition.contDiffAt.comp z (contDiffAt_const.sub
    (Complex.imCLM.contDiff.contDiffAt.div (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.mpr hz)))

theorem upper {z : ℂ} (h : |z.re| < z.im) : value z = 0 := by
  have hh := Complex.norm_le_abs_re_add_abs_im z
  have hy := (abs_nonneg z.re).trans_lt h
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (fun he => by rw [he,Complex.zero_im] at hy; exact hy.ne rfl)
  rw [abs_of_pos hy] at hh
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hn).mpr (by linarith)))

theorem lower {z : ℂ} (h : |z.re| < -z.im) : value z = 1 := by
  have hh := Complex.norm_le_abs_re_add_abs_im z
  have hy : z.im < 0 := neg_pos.mp ((abs_nonneg z.re).trans_lt h)
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (fun he => by rw [he,Complex.zero_im] at hy; exact hy.ne rfl)
  rw [abs_of_neg hy] at hh
  have he : z.im / ‖z‖ ≤ -(1 / 2) := (div_le_iff₀ hn).mpr (by linarith)
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem homogeneous {r : ℝ} (hr : 0 < r) (z : ℂ) : value (r • z) = value z := by
  rw [value,Complex.smul_im,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    mul_div_mul_left _ _ hr.ne',value]

theorem exists_bound : ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, z ≠ 0 → ‖fderiv ℝ value z‖ ≤ B / ‖z‖ := by
  let f := fun z => ‖fderiv ℝ value z‖
  have hc : ContinuousOn f (sphere 0 1) := by
    intro z hz
    have hn : z ≠ 0 := by intro he; subst z; simp at hz
    exact ((smooth hn).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_sphere _ _).image_of_continuousOn hc).bddAbove
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),fun z hz => ?_⟩
  have hr := norm_pos_iff.mpr hz
  let t := ‖z‖⁻¹
  have ht : 0 < t := inv_pos.mpr hr
  have hu : t • z ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact inv_mul_cancel₀ hr.ne'
  have h := fderiv_comp_smul t (f := value) (x := z)
  rw [show (fun w => value (t • w)) = value from funext (homogeneous ht)] at h
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos ht,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((hB (mem_image_of_mem _ hu)).trans (le_max_left ..)) ht.le

end ZilberPink.Energy.Hermitian.EndAngle
