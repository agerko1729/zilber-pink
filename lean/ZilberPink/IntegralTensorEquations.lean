import ZilberPink.DetectorTransport
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Integral equations for tensor filtration levels

In the padded inverse matrix replace the nontrivial block by the
adjugate and the trivial entry by the determinant. This clears a
common determinant factor in each slot, including the trivial ones.
The tensor coordinates of an integral vector now have integral
polynomial numerators with the same denominator.
-/

namespace ZilberPink.Coordinates.Tensor

open MvPolynomial

variable {r m k : ℕ}

private abbrev Pol (r : ℕ) := MvPolynomial (Fin r × Fin r) ℤ

private noncomputable def ev (B : Mat r) : Pol r →+* ℂ :=
  eval₂Hom (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2)

private noncomputable def paddedMinor : Option (Fin r) → Option (Fin r) → Pol r
  | none, none => (Matrix.mvPolynomialX (Fin r) (Fin r) ℤ).det
  | some i, some j => (Matrix.mvPolynomialX (Fin r) (Fin r) ℤ).adjugate i j
  | _, _ => 0

private theorem ev_paddedMinor {B : Mat r} (hB : B.det ≠ 0) (i j : Option (Fin r)) :
    ev B (paddedMinor i j) = B.det * pad B⁻¹ i j := by
  let X := Matrix.mvPolynomialX (Fin r) (Fin r) ℤ
  have hX : (ev B).mapMatrix X = B := Matrix.mvPolynomialX_map_eval₂ (Int.castRingHom ℂ) B
  cases i <;> cases j
  · change ev B X.det = B.det * 1
    rw [(ev B).map_det, hX, mul_one]
  · simp [paddedMinor, pad]
  · simp [paddedMinor, pad]
  · rename_i i j
    have ha : (ev B).mapMatrix X.adjugate = B.det • B⁻¹ := by
      rw [(ev B).map_adjugate, hX, Matrix.inv_def, Ring.inverse_eq_inv, smul_smul,
        mul_inv_cancel₀ hB, one_smul]
    exact congrArg (fun T : Mat r => T i j) ha

private noncomputable def clearedBlock (s t : Slot r m × Slot r m) : Pol r :=
  if s.2 = t.2 then ∏ j, paddedMinor (s.1 j) (t.1 j) else 0

private theorem ev_clearedBlock {B : Mat r} (hB : B.det ≠ 0) (s t : Slot r m × Slot r m) :
    ev B (clearedBlock s t) = B.det ^ m * Stack.block (act m B⁻¹) s t := by
  unfold clearedBlock Stack.block
  split
  · simp only [map_prod, ev_paddedMinor hB, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, act]
  · rw [map_zero, mul_zero]

/-- The determinant-cleared polynomial for an inverse-frame component. -/
noncomputable def tensorNumerator (v : Word r m k → ℤ) (s : Word r m k) :
    MvPolynomial (Fin r × Fin r) ℤ :=
  ∑ t, (∏ i, clearedBlock (s i) (t i)) * C (v t)

theorem eval_tensorNumerator (v : Word r m k → ℤ) (s : Word r m k) {B : Mat r}
    (hB : B.det ≠ 0) :
    eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) (tensorNumerator v s) =
      B.det ^ (m * k) * (rho m k B⁻¹).mulVec (fun t => (v t : ℂ)) s := by
  have hv (t) : ev B (C (v t)) = (v t : ℂ) := eval₂_C _ _ _
  change ev B (tensorNumerator v s) = B.det ^ (m * k) * ∑ t, rho m k B⁻¹ s t * (v t : ℂ)
  simp only [tensorNumerator, map_sum, map_mul, map_prod, ev_clearedBlock hB, hv,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_mul, Finset.mul_sum, mul_assoc, rho, Plucker.power]

/-- Support in weights at least the threshold is cut out by
finitely many integral polynomials on arbitrary invertible frames. -/
theorem integral_weight_equations {v : Word r m k → ℂ} (hv : IntegralVec v)
    (w : ℤ) (a : Fin r → ℤ) (b : ℤ) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ), ∀ B : Mat r, B.det ≠ 0 →
      ((∀ s, weight w a s < b → (rho m k B⁻¹).mulVec v s = 0) ↔
        ∀ p ∈ E, eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) p = 0) := by
  classical
  choose u hu using hv
  let S := Finset.univ.filter (fun s : Word r m k => weight w a s < b)
  refine ⟨S.image (tensorNumerator u), fun B hB => ?_⟩
  have he : (fun s => (u s : ℂ)) = v := funext hu
  simp only [Finset.forall_mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
    eval_tensorNumerator _ _ hB, he, mul_eq_zero, or_iff_right (pow_ne_zero _ hB)]

end ZilberPink.Coordinates.Tensor
