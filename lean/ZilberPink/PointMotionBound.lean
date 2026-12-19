import ZilberPink.PointMotionSpeed
import ZilberPink.PointMotionTrace

/-!
# Metric and grading estimates between two points of a horizontal disk
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set Energy.Dirichlet PuncturedLine WeilHarmonic
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {B : Mat r} {z : ℂ}

theorem exists_grade_distance (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    ∃ s C : ℝ, 0 < s ∧ s < 1 ∧ 0 ≤ C ∧ ∀ (H : ℂ → Mat r),
      (∀ z ∈ Metric.ball 0 1, HorizontalAt w a Q H z) →
      ∀ (U : ℝ), 0 ≤ U → (∀ i, (weilForm w a Q (H 0) i i).re ≤ U) → ∀ t ∈ Icc 0 s,
        (∀ i, (weilForm w a Q (H t) i i).re ≤ 2*U) ∧
          ‖grade w a (H t) - grade w a (H 0)‖ ≤ C*U^2*t := by
  obtain ⟨s,hs,hs',hb⟩ := exists_diagonal_disk w a
  obtain ⟨K,hK,h⟩ := exists_grade_speed Q
  let C := K*(2*r:ℝ)^2
  refine ⟨s,C,hs,by linarith,by positivity,fun H hH U hU hdiag t ht => ?_⟩
  have hr (t : ℝ) (ht : t ∈ Icc 0 s) : ‖(t:ℂ)‖ ≤ s := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
  have hd (t : ℝ) (ht : t ∈ Icc 0 s) (i) : (weilForm w a Q (H t) i i).re ≤ 2*U := by
    have he := hb _ _ hH _ (hr t ht) i
    linarith only [he,hdiag i,hU]
  let G := grading w a H
  let f := G ∘ Complex.ofRealCLM
  have he (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt f (D 1 G t) t ∧ ‖D 1 G t‖ ≤ C*U^2 := by
    have hn := (hr t ht).trans_lt hs'
    have hz : (t:ℂ) ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr (hn.trans (by norm_num))
    have hg := smooth_grade ((Metric.isOpen_ball.eventually_mem hz).mono (hH ·))
    have ha := (hg.diff.hasFDerivAt.comp t Complex.ofRealCLM.hasFDerivAt).hasDerivAt
    refine ⟨ha,?_⟩
    have hp := (norm_nonneg _).trans (TraceDistance.norm_le_trace (weil_posDef (hH _ hz).1))
    calc
      _ ≤ K * (weilForm w a Q (H t)).trace.re^2 := h w a H hH _ hn
      _ ≤ K * (r * (2*U))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (trace_of_diagonal (hd t ht)) _) hK
      _ = _ := by dsimp only [C]; ring
  have hl := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le (fun t ht => (he t ht).1.differentiableAt)
    (fun t ht => (he t ht).1.deriv.symm ▸ (he t ht).2) (left_mem_Icc.mpr hs.le) ht
  refine ⟨hd t ht,?_⟩
  change ‖grade w a (H t) - grade w a (H (0:ℝ))‖ ≤ C*U^2 * ‖t-0‖ at hl
  simpa only [Complex.ofReal_zero,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] using hl

end
end ZilberPink.Coordinates.DiskMetric
