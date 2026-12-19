import ZilberPink.HCSimilitude

/-!
# A rational section of the polarization adjoint

The positive Weil form restricts to a positive definite form on an
injective Hodge image. Hence the restriction of the polarization is
nondegenerate. Its inverse gives a section with the original image.
-/

namespace ZilberPink.Coordinates.MTQuotient

open scoped ComplexOrder

variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ}
  {B : Mat r} {C : Mat s} {Q : Matrix (Fin r) (Fin r) ℚ} {R : Matrix (Fin s) (Fin s) ℚ}
  {A : Matrix (Fin r) (Fin s) ℂ}

private theorem rational_inv {N : Mat r} (hN : IsUnit N.det)
    (σ : ℂ ≃+* ℂ) (hf : N.map σ = N) : (N⁻¹).map σ = N⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  have h := congrArg (fun T : Mat r => T.map σ) (N.mul_nonsing_inv hN)
  simpa only [Matrix.map_mul, hf, Matrix.map_one _ (map_zero σ) (map_one σ)] using h

private theorem rational_form (N : Matrix (Fin r) (Fin r) ℚ) (σ : ℂ ≃+* ℂ) :
    (N.map (algebraMap ℚ ℂ)).map σ = N.map (algebraMap ℚ ℂ) := by
  ext i j
  simp

theorem restricted_form_unit (hB : Polarized w a Q B)
    (hr : ∀ σ : ℂ ≃+* ℂ, A.map σ = A) (hi : Function.Injective A.mulVec)
    (ht : A * torusOperator w b C Complex.I = torusOperator w a B Complex.I * A) :
    IsUnit (A.transpose * Q.map (algebraMap ℚ ℂ) * A).det := by
  have he : A.conjTranspose = A.transpose := by
    ext i j
    obtain ⟨q, hq⟩ := rational_of_fixed (fun σ => congrFun (congrFun (hr σ) j) i)
    simp [← hq]
  let K := A.transpose * Q.map (algebraMap ℚ ℂ) * A
  have hp := (weil_posDef hB).conjTranspose_mul_mul_same hi
  have hh : A.conjTranspose * ((Q.map (algebraMap ℚ ℂ)).transpose * torusOperator w a B Complex.I) * A =
      K.transpose * torusOperator w b C Complex.I := by
    simp only [he, K, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ht]
  rw [hh] at hp
  have hu := ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit).ne_zero
  rw [Matrix.det_mul, Matrix.det_transpose] at hu
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hu)

/-- The chosen right inverse has image in the original substructure. -/
theorem exists_adjoint (hB : Polarized w a Q B) (hC : Polarized w b R C)
    (hr : ∀ σ : ℂ ≃+* ℂ, A.map σ = A) (hi : Function.Injective A.mulVec)
    (ht : A * torusOperator w b C Complex.I = torusOperator w a B Complex.I * A) :
    ∃ P : MTQuotient r s, R.map (algebraMap ℚ ℂ) * P.q = A.transpose * Q.map (algebraMap ℚ ℂ) ∧
      P.sectionMap = A * (A.transpose * Q.map (algebraMap ℚ ℂ) * A)⁻¹ * R.map (algebraMap ℚ ℂ) := by
  let L := R.map (algebraMap ℚ ℂ)
  let E := A.transpose * Q.map (algebraMap ℚ ℂ)
  let K := E * A
  have hl : IsUnit L.det := hC.form_unit
  have hk : IsUnit K.det := restricted_form_unit hB hr hi ht
  have he (σ : ℂ ≃+* ℂ) : E.map σ = E := by
    simp only [E, Matrix.map_mul, Matrix.transpose_map, hr, rational_form]
  have hj (σ : ℂ ≃+* ℂ) : K.map σ = K := by
    simp only [K, Matrix.map_mul, hr, he]
  let P : MTQuotient r s := {
    q := L⁻¹ * E
    sectionMap := A * K⁻¹ * L
    right_inv := by
      calc
        _ = L⁻¹ * (K * K⁻¹) * L := by simp only [K, Matrix.mul_assoc]
        _ = 1 := by rw [K.mul_nonsing_inv hk, Matrix.mul_one, L.nonsing_inv_mul hl]
    rational_q := fun σ => by rw [Matrix.map_mul, rational_inv hl σ (rational_form R σ), he]
    rational_section := fun σ => by
      rw [Matrix.map_mul, Matrix.map_mul, hr, rational_inv hk σ (hj σ), show L.map σ = L from rational_form R σ] }
  refine ⟨P, ?_, rfl⟩
  change L * (L⁻¹ * E) = E
  rw [← Matrix.mul_assoc, L.mul_nonsing_inv hl, Matrix.one_mul]

end ZilberPink.Coordinates.MTQuotient
