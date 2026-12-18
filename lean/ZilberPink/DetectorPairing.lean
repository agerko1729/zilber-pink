import Mathlib.Analysis.Matrix.Order
import ZilberPink.DetectorAction

/-!
# Pairings on the tensor space of ordered minors

The representation respects matrix products, transpose and conjugation.
It carries congruences of bilinear forms to congruences on the tensor
space. Positive definite Hermitian matrices stay positive definite by
factorization as the product of an adjoint with an invertible matrix.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

theorem pairing_eq_dotProduct (Q : Matrix (Fin r) (Fin r) ℚ) (v u : Vec r) :
    pairing Q v u = dotProduct v ((Q.map (algebraMap ℚ ℂ)).mulVec u) := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, (Q i j : ℂ) * v i * u j) = v i * ∑ j, (Q i j : ℂ) * u j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

private theorem dotProduct_congruence {I : Type} [Fintype I]
    (A B : Matrix I I ℂ) (v u : I → ℂ) :
    dotProduct (A.mulVec v) (B.mulVec (A.mulVec u)) =
      dotProduct v ((A.transpose * B * A).mulVec u) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

theorem pairing_isometry_iff (Q Q' : Matrix (Fin r) (Fin r) ℚ) (A : Mat r) :
    (∀ v u, pairing Q (A.mulVec v) (A.mulVec u) = pairing Q' v u) ↔
      A.transpose * Q.map (algebraMap ℚ ℂ) * A = Q'.map (algebraMap ℚ ℂ) := by
  simp only [pairing_eq_dotProduct, dotProduct_congruence]
  constructor
  · intro h
    ext i j
    simpa only [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
      using h (Pi.single i 1) (Pi.single j 1)
  · intro h v u
    rw [h]

namespace Tensor

variable (m k : ℕ)

theorem rho_transpose (A : Mat r) : rho m k A.transpose = (rho m k A).transpose := by
  have ha : act m A.transpose = (act m A).transpose := by
    ext i j
    apply Finset.prod_congr rfl
    intro l _
    cases i l <;> cases j l <;> rfl
  ext i j
  simp only [rho, Plucker.power, Matrix.transpose_apply, ha]
  apply Finset.prod_congr rfl
  intro l _
  simp only [Stack.block, Matrix.transpose_apply, eq_comm]

theorem rho_conjTranspose (A : Mat r) :
    rho m k A.conjTranspose = (rho m k A).conjTranspose := by
  change rho m k (A.map (starRingEnd ℂ)).transpose = ((rho m k A).map (starRingEnd ℂ)).transpose
  rw [rho_transpose, rho_conj]

/-- Bilinear pairing induced by the rational form on the original space. -/
noncomputable def pair (Q : Matrix (Fin r) (Fin r) ℚ) (v u : Word r m k → ℂ) : ℂ :=
  dotProduct v ((rho m k (Q.map (algebraMap ℚ ℂ))).mulVec u)

theorem pair_isometry {Q Q' : Matrix (Fin r) (Fin r) ℚ} {A : Mat r}
    (h : ∀ v u, pairing Q (A.mulVec v) (A.mulVec u) = pairing Q' v u)
    (v u : Word r m k → ℂ) :
    pair m k Q ((rho m k A).mulVec v) ((rho m k A).mulVec u) = pair m k Q' v u := by
  unfold pair
  rw [dotProduct_congruence, ← rho_transpose, ← rho_mul, ← rho_mul,
    (pairing_isometry_iff Q Q' A).mp h]

theorem rho_isUnit {A : Mat r} (h : IsUnit A) : IsUnit (rho m k A) := by
  let f : Mat r →* Matrix (Word r m k) (Word r m k) ℂ :=
    { toFun := rho m k, map_one' := rho_one m k, map_mul' := rho_mul m k }
  exact h.map f

open scoped ComplexOrder MatrixOrder

theorem rho_posDef {A : Mat r} (h : A.PosDef) : (rho m k A).PosDef := by
  obtain ⟨B, hB, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp h.isStrictlyPositive
  rw [Matrix.star_eq_conjTranspose, rho_mul, rho_conjTranspose]
  exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit (rho_isUnit m k hB))

/-- If twisting the original form by an operator gives a positive
definite Hermitian form, the tensor pairing is positive on the
nonzero vectors fixed by the corresponding tensor operator. -/
theorem pair_pos_of_fixed {Q : Matrix (Fin r) (Fin r) ℚ} {C : Mat r}
    (hp : ((Q.map (algebraMap ℚ ℂ)).transpose * C).PosDef)
    {v : Word r m k → ℂ} (hv : v ≠ 0) (hf : (rho m k C).mulVec v = v) :
    0 < pair m k Q v (star v) := by
  have h := (rho_posDef m k hp).dotProduct_mulVec_pos hv
  rw [rho_mul, rho_transpose, ← Matrix.mulVec_mulVec, hf, Matrix.dotProduct_transpose_mulVec] at h
  exact h

end Tensor
end ZilberPink.Coordinates
