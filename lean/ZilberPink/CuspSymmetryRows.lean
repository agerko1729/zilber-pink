import ZilberPink.CuspSymmetryCommute

/-!
# Bounded rows for scaled Weil images of the adapted basis
-/

namespace ZilberPink.Coordinates.CuspSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Module WeightDescent DiskMetric WeightEstimate UniformClass PeriodSymmetry
open scoped Matrix.Norms.Elementwise
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} {e : RationalChange r} {b : Basis (Fin r) ℂ (Vec r)}
    {f : Fin r → ℝ} {A C : ℝ}

def scale (b : Basis (Fin r) ℂ (Vec r)) (f : Fin r → ℝ) : Mat r :=
  diagonal (fun i => (f i : ℂ)⁻¹) * rows b

def images (b : Basis (Fin r) ℂ (Vec r)) (f : Fin r → ℝ) (w : ℤ) (a : Fin r → ℤ)
    (B : Mat r) : Mat r := scale b f * (torusOperator w a B Complex.I).transpose

theorem images_det (hB : Polarized w a Q B) (hf : ∏ i, f i = 1) :
    (images b f w a B).det = (rows b).det * (torusOperator w a 1 Complex.I).det := by
  have hh : (∏ i, (f i : ℂ)) = 1 := by exact_mod_cast hf
  rw [images,scale,det_mul,det_transpose,det_mul,det_diagonal,Finset.prod_inv_distrib,hh,inv_one,one_mul]
  congr 1
  unfold torusOperator
  simp only [inv_one,one_mul,mul_one,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  rw [mul_right_comm B.det,mul_inv_cancel₀ hB.basis,one_mul]

theorem images_ne (hB : Polarized w a Q B) :
    (rows b).det * (torusOperator w a 1 Complex.I).det ≠ 0 := by
  have h := nonzero b hB
  rw [weilForm,det_mul,← mul_assoc] at h
  exact mul_ne_zero (rows_det b) (right_ne_zero_of_mul h)

theorem images_apply (i j : Fin r) :
    images b f w a B i j = (f i:ℂ)⁻¹ * (torusOperator w a B Complex.I).mulVec (b i) j := by
  rw [images,scale,mul_assoc,diagonal_mul]
  congr 1
  exact dotProduct_comm _ _

theorem images_bound (hA : 0 ≤ A) (hf : ∀ i, 0 < f i)
    (ha : ∀ i, ‖(torusOperator w a B Complex.I).mulVec (b i)‖ ≤ A*f i) :
    ‖images b f w a B‖ ≤ A := by
  refine (pi_norm_le_iff_of_nonneg hA).mpr fun i => (pi_norm_le_iff_of_nonneg hA).mpr fun j => ?_
  rw [images_apply,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hf i),inv_mul_eq_div]
  exact (div_le_iff₀ (hf i)).mpr ((norm_le_pi_norm _ j).trans (ha i))

end
end ZilberPink.Coordinates.CuspSymmetry
