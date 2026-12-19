import Mathlib.Analysis.Matrix.Order
import ZilberPink.ENAction
import ZilberPink.ENWeightZero
import ZilberPink.HCSimilitude
import ZilberPink.TorusReal

/-!
# Polarization of the endomorphism structure

The form is the original polarization tensored with its inverse
transpose. Its Weil form is the Kronecker product of the original
positive definite Weil form and its inverse transpose.
-/

namespace ZilberPink.Coordinates.EndHodge

variable {r : ℕ}

noncomputable def form (Q : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin (r*r)) (Fin (r*r)) ℚ :=
  pair Q Q⁻¹

private theorem pair_inv_smul {K : Type*} [Field K] {Q : Matrix (Fin r) (Fin r) K}
    (hq : Q.det ≠ 0) {c : K} (hc : c ≠ 0) : pair (c • Q) (c • Q)⁻¹ = pair Q Q⁻¹ := by
  have he : (c • Q)⁻¹ = c⁻¹ • Q⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Q.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hq)]
  rw [he]
  ext x y
  obtain ⟨i,j,rfl⟩ := exists_index x
  obtain ⟨k,l,rfl⟩ := exists_index y
  simp only [pair_index, Matrix.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]

theorem action_smul {Q : Mat r} (hq : Q.det ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    action (c • Q) = action Q := pair_inv_smul hq hc

variable {w : ℤ} {a : Fin r → ℤ} {Q R : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem form_map (hq : Q.det ≠ 0) :
    (form Q).map (algebraMap ℚ ℂ) = action (Q.map (algebraMap ℚ ℂ)) := by
  rw [form, pair_map, map_inv _ hq, action]

theorem form_det_ne (hq : Q.det ≠ 0) : (form Q).det ≠ 0 := by
  have he : form Q * pair Q⁻¹ Q = 1 := by
    rw [form, pair_mul, Q.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hq), pair_one]
  intro h
  have hh := congrArg Matrix.det he
  simp only [Matrix.det_mul, h, zero_mul, Matrix.det_one, zero_ne_one] at hh

theorem form_transpose (hB : Polarized w a Q B) : (form Q).transpose = form Q := by
  have he : Q.transpose = (-1 : ℚ) ^ w • Q := Matrix.ext fun i j => hB.parity j i
  rw [form, pair_transpose, Matrix.transpose_nonsing_inv, he]
  exact pair_inv_smul hB.nondegenerate (zpow_ne_zero _ (by norm_num))

theorem pairing_transport (hq : Q.det ≠ 0) (hr : R.det ≠ 0) {T : Mat r}
    (he : ∀ v u, pairing Q (T.mulVec v) (T.mulVec u) = pairing R v u) (v u : Vec (r*r)) :
    pairing (form Q) ((action T).mulVec v) ((action T).mulVec u) = pairing (form R) v u := by
  refine (pairing_isometry_iff _ _ _).mpr ?_ v u
  rw [form_map hq, form_map hr, ← action_transpose, ← action_mul, ← action_mul,
    (pairing_isometry_iff _ _ _).mp he]

open scoped ComplexOrder

theorem action_posDef {T : Mat r} (ht : T.PosDef) : (action T).PosDef :=
  (ht.kronecker ht.inv.transpose).submatrix finProdFinEquiv.symm.injective

theorem polarized (hB : Polarized w a Q B) :
    Polarized 0 (label a) (form Q) (action B) := by
  refine polarized_zero_of_torus (action_det_ne hB.basis) (form_det_ne hB.nondegenerate)
    (form_transpose hB) ?_ ?_ ?_
  · intro z hz
    rw [← action_torusOperator w a hB.basis hz,
      ← action_map_hom _ (torus_invertible w a B hB.basis (torusOperator_mem w a B hB.basis hz)),
      torusOperator_conj hB]
  · intro z hz
    apply (pairing_isometry_iff _ _ _).mpr
    rw [← action_torusOperator w a hB.basis hz, form_map hB.nondegenerate, ← action_transpose,
      ← action_mul, ← action_mul, hB.torusOperator_pull hz]
    exact action_smul hB.form_unit.ne_zero (mul_ne_zero (zpow_ne_zero _ hz) (zpow_ne_zero _ (star_ne_zero.mpr hz)))
  · rw [← action_torusOperator w a hB.basis Complex.I_ne_zero, form_map hB.nondegenerate,
      ← action_transpose, ← action_mul]
    exact action_posDef (weil_posDef hB)

end ZilberPink.Coordinates.EndHodge
