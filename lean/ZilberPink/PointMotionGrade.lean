import ZilberPink.WeilHarmonicConjugation
import ZilberPink.ABRWeil
import ZilberPink.CuspSymmetryCommute
import ZilberPink.DirichletDistanceNorm

/-!
# The grading velocity along a real interval

The two complex components of the grading derivative
recover its real velocity from the transverse metric velocity.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set Energy.Dirichlet PuncturedLine WeilHarmonic
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {B : Mat r} {z : ℂ}

theorem grading_velocity (h : ∀ᶠ x in 𝓝 z, HorizontalAt w a Q H x) :
    D 1 (grading w a H) z = Complex.I • ((metric w a Q H z)⁻¹ * D Complex.I (metric w a Q H) z) := by
  have hp := speed_grade h
  have hn := anti_grade h
  let F := metric w a Q H
  let G := grading w a H
  change (F z)⁻¹ * W hol F z = -W hol G z at hp
  change (F z)⁻¹ * W (bar hol) F z = W (bar hol) G z at hn
  change D 1 G z = Complex.I • ((F z)⁻¹ * D Complex.I F z)
  have hneg (f : ℂ → Mat r) : D (-Complex.I) f z = -D Complex.I f z := map_neg _ _
  simp only [W,bar,hol,Pi.add_apply,Pi.smul_apply,neg_neg,hneg,smul_neg,mul_add,mul_neg,
    Matrix.mul_smul] at hp hn
  ext i j
  have h₁ := congrFun (congrFun hp i) j
  have h₂ := congrFun (congrFun hn i) j
  simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul] at h₁ h₂ ⊢
  linear_combination (h₁ - h₂)/2

theorem norm_inv_weil (hB : Polarized w a Q B) :
    ‖(weilForm w a Q B)⁻¹‖ ≤ ‖((Q.map (algebraMap ℚ ℂ)).transpose)⁻¹‖^2 * (weilForm w a Q B).trace.re := by
  let P := ((Q.map (algebraMap ℚ ℂ)).transpose)⁻¹
  let F := weilForm w a Q B
  have hp : P * F = torusOperator w a B Complex.I := Tensor.torusOperator_of_weil hB
  have he : P * F * P * F = (-1:ℂ)^w • (1:Mat r) := by
    rw [mul_assoc (P*F),hp,CuspSymmetry.weil_sq hB]
  have hu := unitdet (weil_posDef hB)
  have h : P * F * P = (-1:ℂ)^w • F⁻¹ := by
    rw [← mul_one (P*F*P),← Matrix.mul_nonsing_inv F hu,← mul_assoc,he,Matrix.smul_mul,one_mul]
  have hj : ‖P * F * P‖ = ‖F⁻¹‖ := by rw [h,norm_smul,norm_zpow,norm_neg,norm_one,_root_.one_zpow,one_mul]
  calc
    ‖F⁻¹‖ = ‖P * F * P‖ := hj.symm
    _ ≤ ‖P * F‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ (‖P‖ * ‖F‖) * ‖P‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖P‖^2 * ‖F‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (TraceDistance.norm_le_trace (weil_posDef hB)) (_root_.sq_nonneg _)

end
end ZilberPink.Coordinates.DiskMetric
