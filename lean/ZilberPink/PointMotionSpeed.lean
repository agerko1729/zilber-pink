import ZilberPink.PointMotionGrade
import ZilberPink.WeilDiskSpeed
import ZilberPink.ExtensionGeometryDisk

/-!
# Grading velocity controlled by the metric trace
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set Energy.Dirichlet PuncturedLine WeilHarmonic
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {B : Mat r} {z : ℂ}

private theorem onDisk_translate (h : ∀ t ∈ Metric.ball 0 1, HorizontalAt w a Q H t) (hz : ‖z‖ < 1/2) :
    OnDisk w a Q (fun t => H (z+t)) (1/2) := by
  intro t ht
  have hu : z+t ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr
    ((norm_add_le _ _).trans_lt (by linarith only [ht,hz]))
  filter_upwards [(continuousAt_const.add continuousAt_id).eventually (Metric.isOpen_ball.eventually_mem hu)]
    with s hs
  exact (horizontalAt_translate z).mpr (h _ hs)

theorem exists_grade_speed (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : ℤ) (a : Fin r → ℤ) (H : ℂ → Mat r),
      (∀ t ∈ Metric.ball 0 1, HorizontalAt w a Q H t) → ∀ z, ‖z‖ < 1/2 →
        ‖D 1 (grading w a H) z‖ ≤ K * (weilForm w a Q (H z)).trace.re^2 := by
  obtain ⟨C,hC,h⟩ := exists_cartan_bound r
  let P := ((Q.map (algebraMap ℚ ℂ)).transpose)⁻¹
  refine ⟨‖P‖^2 * Real.sqrt C,by positivity,fun w a H hh z hz => ?_⟩
  let F := metric w a Q H
  have hu : z ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr (hz.trans (by norm_num))
  have hv := (Metric.isOpen_ball.eventually_mem hu).mono (hh ·)
  have hp := (hh z hu).1
  have hf := weil_posDef hp
  let d := D Complex.I F z
  let e := (F z).trace.re
  have he : 0 ≤ e := (norm_nonneg _).trans (TraceDistance.norm_le_trace hf)
  have hcart : Energy.Hermitian.cartanSq (F z) d ≤ C := by
    have h₁ := h w a Q _ (onDisk_translate hh hz) Complex.I
    change Energy.Hermitian.cartanSq (F (z+0)) (fderiv ℝ (fun t => F (z+t)) 0 Complex.I) ≤ _ at h₁
    have he : fderiv ℝ (fun t => F (z+t)) (0:ℂ) Complex.I = d := by
      have he := DFunLike.congr_fun (fderiv_comp_add_left (𝕜 := ℝ) (f := F) (x := 0) z) Complex.I
      rw [add_zero] at he
      exact he
    rw [add_zero,Complex.norm_I,one_pow,mul_one] at h₁
    exact he ▸ h₁
  have hd : ‖d‖ ≤ e * Real.sqrt C := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hC.le]
    exact (TraceDistance.norm_tangent hf d).trans (mul_le_mul_of_nonneg_left hcart (_root_.sq_nonneg _))
  rw [grading_velocity hv,norm_smul,Complex.norm_I,one_mul]
  calc
    _ ≤ ‖(F z)⁻¹‖ * ‖d‖ := norm_mul_le _ _
    _ ≤ (‖P‖^2 * e) * (e * Real.sqrt C) :=
      mul_le_mul (norm_inv_weil hp) hd (norm_nonneg _) (by positivity)
    _ = (‖P‖^2 * Real.sqrt C) * e^2 := by ring

end
end ZilberPink.Coordinates.DiskMetric
