import ZilberPink.Similitude
import ZilberPink.HodgeMetric
import ZilberPink.MTQuotientGroup

/-!
# The adjoint of a Hodge map

The torus operator scales a polarization by a factor depending only
on the weight and the torus parameter. For equal weights the two
factors coincide, so taking adjoints reverses the intertwining equation.
-/

namespace ZilberPink.Coordinates

variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ}

theorem Polarized.form_unit (hB : Polarized w a Q B) :
    IsUnit (Q.map (algebraMap ℚ ℂ)).det := by
  change IsUnit ((algebraMap ℚ ℂ).mapMatrix Q).det
  rw [← RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr hB.nondegenerate)

theorem Polarized.torusOperator_pull (hB : Polarized w a Q B) {z : ℂ} (hz : z ≠ 0) :
    (torusOperator w a B z).transpose * Q.map (algebraMap ℚ ℂ) * torusOperator w a B z =
      (z ^ w * (star z) ^ w) • Q.map (algebraMap ℚ ℂ) := by
  let N := Q.map (algebraMap ℚ ℂ)
  let c := z ^ w * (star z) ^ w
  let d := fun i => z ^ a i * (star z) ^ (w - a i)
  let D := Matrix.diagonal d
  let P := B.transpose * N * B
  have he : D.transpose * P * D = c • P := by
    ext i j
    simp only [D, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.smul_apply, smul_eq_mul, mul_right_comm (d i)]
    by_cases h : a i + a j = w
    · have hd : d i * d j = c := by
        unfold d c
        rw [mul_mul_mul_comm, ← zpow_add₀ hz, ← zpow_add₀ (star_ne_zero.mpr hz), h,
          show w - a i + (w - a j) = w by omega]
      rw [hd]
    · have hp : P i j = pairing Q (B.col i) (B.col j) := by
        unfold P
        rw [pairing_eq_dotProduct, mul_assoc]
        rfl
      have hv : P i j = 0 :=
        hp.trans (hB.orthogonal _ _ _ _ (column_in_piece a B i) (column_in_piece a B j) h)
      rw [hv, mul_zero, mul_zero]
  have hv := B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB.basis)
  change (B * D * B⁻¹).transpose * N * (B * D * B⁻¹) = c • N
  calc
    _ = B⁻¹.transpose * (D.transpose * P * D) * B⁻¹ := by
      simp only [P, Matrix.transpose_mul, mul_assoc]
    _ = c • ((B * B⁻¹).transpose * N * (B * B⁻¹)) := by
      rw [he]
      simp only [P, Matrix.transpose_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
    _ = _ := by rw [hv, Matrix.transpose_one, one_mul, mul_one]

namespace MTQuotient

variable {b : Fin s → ℤ} {C : Mat s} {R : Matrix (Fin s) (Fin s) ℚ}
    {A : Matrix (Fin r) (Fin s) ℂ} {P : MTQuotient r s}

theorem compatible_of_adjoint (hB : Polarized w a Q B) (hC : Polarized w b R C)
    (hA : ∀ z : ℂ, z ≠ 0 → A * torusOperator w b C z = torusOperator w a B z * A)
    (hp : R.map (algebraMap ℚ ℂ) * P.q = A.transpose * Q.map (algebraMap ℚ ℂ)) :
    P.Compatible w a B b C := by
  intro z hz
  let T := torusOperator w a B z
  let U := torusOperator w b C z
  let K := Q.map (algebraMap ℚ ℂ)
  let L := R.map (algebraMap ℚ ℂ)
  let c := z ^ w * (star z) ^ w
  have ht : T.transpose * K * T = c • K := hB.torusOperator_pull hz
  have hu : U.transpose * L * U = c • L := hC.torusOperator_pull hz
  have he : A * U = T * A := hA z hz
  change L * P.q = A.transpose * K at hp
  have hj : IsUnit (U.transpose * L).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact (isUnit_iff_ne_zero.mpr
      (torus_invertible w b C hC.basis (torusOperator_mem w b C hC.basis hz))).mul hC.form_unit
  have hh : (U.transpose * L) * (P.q * T) = (U.transpose * L) * (U * P.q) := by
    calc
      _ = (A * U).transpose * K * T := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc U.transpose, hp, Matrix.transpose_mul,
          ← Matrix.mul_assoc U.transpose]
      _ = A.transpose * (T.transpose * K * T) := by rw [he]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (U.transpose * L * U) * P.q := by rw [ht, hu, Matrix.mul_smul, Matrix.smul_mul, hp]
      _ = _ := Matrix.mul_assoc _ _ _
  have h := congrArg (fun X => (U.transpose * L)⁻¹ * X) hh
  simpa only [← Matrix.mul_assoc (U.transpose * L)⁻¹ (U.transpose * L),
    Matrix.nonsing_inv_mul _ hj, Matrix.one_mul] using h

end MTQuotient
end ZilberPink.Coordinates
