import ZilberPink.DirichletIterationDistortion

/-!
# Bounds on the Jacobian and inverse directions uniform in the parameter
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff


open Dirichlet Hermitian Dilatation
variable {U : Set ℂ} (Q : Deformation U) (t z : ℂ)

theorem jacobian_le : |(fderiv ℝ (Q.e t) z).det| ≤ 8 := by
  let L := fderiv ℝ (Q.e t) z
  have hu (a : ℂ) (ha : ‖a‖ = 1) : ‖L a‖ ≤ 2 := by
    have h := (L-ContinuousLinearMap.id ℝ ℂ).le_opNorm a
    rw [ha,mul_one] at h
    have h' : ‖L a-a‖ ≤ 1/16 := h.trans (Q.bound t z)
    linarith [norm_sub_norm_le (L a) a]
  have hp (v w : ℂ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : |(L v).re * (L w).im| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul ((Complex.abs_re_le_norm _).trans (hu v hv))
      ((Complex.abs_im_le_norm _).trans (hu w hw)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  change |L.det| ≤ 8
  rw [Dilatation.det_eq,wedge,mul_comm (L 1).im]
  exact (abs_sub _ _).trans ((add_le_add (hp _ _ norm_one Complex.norm_I)
    (hp _ _ Complex.norm_I norm_one)).trans (by norm_num))

def direction (v : ℂ) := fderiv ℝ (Q.e t).symm (Q.e t z) v


theorem direction_mem (v : ℂ) (hv : ‖v‖ = 1) : direction Q t z v ∈ closedBall 0 2 := by
  let L := fderiv ℝ (Q.e t) z
  let N := fderiv ℝ (Q.e t).symm (Q.e t z)
  have he : L.comp N = ContinuousLinearMap.id ℝ ℂ := by
    have hd := fderiv_comp (Q.e t z) ((Q.smooth t).differentiable (by simp) _)
      ((Q.inv t).differentiable (by simp) _)
    have h : Q.e t ∘ (Q.e t).symm = id := funext (Q.e t).apply_symm_apply
    rw [h,fderiv_id,(Q.e t).symm_apply_apply] at hd
    exact hd.symm
  have hh : L (N v) = v := DFunLike.congr_fun he v
  have hl : ‖L (N v) - N v‖ ≤ 1/16 * ‖N v‖ :=
    ((L-ContinuousLinearMap.id ℝ ℂ).le_opNorm _).trans (mul_le_mul_of_nonneg_right (Q.bound t z) (norm_nonneg _))
  rw [hh,norm_sub_rev] at hl
  rw [mem_closedBall,dist_zero_right]
  change ‖N v‖ ≤ 2
  linarith [norm_sub_norm_le (N v) v]

end
end ZilberPink.Energy.TrialSmooth
