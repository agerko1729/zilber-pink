import ZilberPink.SpinRotateIsometry
import ZilberPink.ENAction
import ZilberPink.DetectorPairing

/-! Rational orthogonal changes from the Cayley transform. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

local notation "ι" => algebraMap ℚ ℂ

def cayley {K : Type} [Field K] (X : Square 3 K) : Square 3 K := (1+X) * (1-X)⁻¹

theorem cayley_zero : cayley (0 : Mat 3) = 1 := by simp [cayley]

theorem continuousAt_cayley {X : Mat 3} (h : (1-X).det ≠ 0) : ContinuousAt cayley X := by
  have hi : ContinuousAt Inv.inv (1-X) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h
  exact (continuousAt_const.add continuousAt_id).mul (hi.comp (continuousAt_const.sub continuousAt_id))

theorem cayley_form {Q X : Mat 3} (hx : X.transpose * Q = -(Q * X)) (hd : (1-X).det ≠ 0) :
    (cayley X).transpose * Q * cayley X = Q := by
  let A := 1 + X
  let C := 1 - X
  have h : IsUnit C.det := isUnit_iff_ne_zero.mpr hd
  have he : A.transpose * Q * A = C.transpose * Q * C := by
    simp only [A,C,transpose_add,transpose_sub,transpose_one,mul_add,mul_sub,add_mul,sub_mul,
      one_mul,mul_one,hx]
    abel
  change (A*C⁻¹).transpose * Q * (A*C⁻¹) = _
  calc
    _ = (C⁻¹).transpose * (A.transpose * Q * A) * C⁻¹ := by simp only [transpose_mul,mul_assoc]
    _ = Q := by
      rw [he,←mul_assoc,←mul_assoc,←transpose_mul,mul_nonsing_inv C h,transpose_one,one_mul,
        mul_nonsing_inv_cancel_right _ _ h]

theorem rational_cayley {Q X : Square 3 ℚ} (hx : X.transpose * Q = -(Q * X))
    (hp : (1 + X.map ι).det ≠ 0) (hn : (1 - X.map ι).det ≠ 0) :
    ∃ R : RationalChange 3, Isom Q R ∧ R.l = cayley (X.map ι) := by
  have det_eq (A : Square 3 ℚ) : (A.map ι).det = ι A.det := ((ι).map_det A).symm
  have he : (1-X).map ι = 1-X.map ι := by ext; simp [one_apply, apply_ite]
  have hne : (1-X).det ≠ 0 := by
    intro h
    apply hn
    rw [← he,det_eq,h,map_zero]
  have hm : (cayley X).map ι = cayley (X.map ι) := by
    simp only [cayley,Matrix.map_mul,EndHodge.map_inv ι hne,he]
    congr 1
    ext; simp [one_apply, apply_ite]
  have hdet : (cayley X).det ≠ 0 := by
    intro h
    have hz : (cayley (X.map ι)).det = 0 := by rw [←hm,det_eq,h,map_zero]
    rw [cayley,det_mul] at hz
    exact mul_ne_zero hp (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hn)).ne_zero hz
  refine ⟨changeOfMatrix (cayley X) hdet, ?_, hm⟩
  apply (pairing_isometry_iff _ _ _).mpr
  change ((cayley X).map ι).transpose * Q.map ι * (cayley X).map ι = _
  rw [hm]
  refine cayley_form ?_ hn
  change X.transpose.map ι * Q.map ι = _
  rw [← Matrix.map_mul, hx, ← Matrix.map_mul]
  ext; simp only [Matrix.neg_apply,Matrix.map_apply,map_neg]

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
