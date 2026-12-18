import ZilberPink.Twist

/-!
# Lattice transitions and polarizations on the weight-zero tensors

The matrix entries are polynomials over the integers. We use the
same formula over ℤ for chart changes and over ℚ for the pairing.
-/

namespace ZilberPink.Coordinates.Twist

open Tensor

variable {r : ℕ} (m k : ℕ) (w : ℤ)
variable {R : Type} [CommRing R]

private def padEntry (A : Matrix (Fin r) (Fin r) R) : Option (Fin r) → Option (Fin r) → R
  | none, none => 1
  | some i, some j => A i j
  | _, _ => 0

/-- Integral polynomial formula for the restricted tensor action. -/
noncomputable def liftRep (A : Matrix (Fin r) (Fin r) R) :
    Matrix (Fin (size r m k w)) (Fin (size r m k w)) R := fun i j =>
  ∏ l, if (idx r m k w i l).2 = (idx r m k w j l).2 then
    ∏ s, padEntry A ((idx r m k w i l).1 s) ((idx r m k w j l).1 s) else 0

theorem map_liftRep (φ : R →+* ℂ) (A : Matrix (Fin r) (Fin r) R) :
    (liftRep m k w A).map φ = rep m k w (A.map φ) := by
  have hp (i j : Option (Fin r)) : φ (padEntry A i j) = pad (A.map φ) i j := by
    cases i <;> cases j <;> simp [padEntry, pad]
  ext i j
  simp only [Matrix.map_apply, liftRep, rep, Matrix.submatrix_apply, rho, Plucker.power,
    map_prod, Stack.block]
  apply Finset.prod_congr rfl
  intro l _
  split
  · simp only [map_prod, hp, act]
  · exact map_zero φ

private theorem eq_of_map {s : ℕ} (φ : R →+* ℂ) (hi : Function.Injective φ)
    {A B : Matrix (Fin s) (Fin s) R} (h : A.map φ = B.map φ) : A = B :=
  Matrix.ext fun i j => hi (congrArg (fun M => M i j) h)

theorem liftRep_one (φ : R →+* ℂ) (hi : Function.Injective φ) :
    liftRep m k w (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  apply eq_of_map φ hi
  rw [map_liftRep, Matrix.map_one _ φ.map_zero φ.map_one, rep_one,
    Matrix.map_one _ φ.map_zero φ.map_one]

theorem liftRep_mul (φ : R →+* ℂ) (hi : Function.Injective φ)
    (A B : Matrix (Fin r) (Fin r) R) :
    liftRep m k w (A * B) = liftRep m k w A * liftRep m k w B := by
  apply eq_of_map φ hi
  simp only [map_liftRep, Matrix.map_mul, rep_mul]

theorem rep_isometry {Q P : Matrix (Fin r) (Fin r) ℚ} {T : Mat r}
    (h : ∀ v u, pairing Q (T.mulVec v) (T.mulVec u) = pairing P v u) :
    ∀ v u, pairing (liftRep m k w Q) ((rep m k w T).mulVec v) ((rep m k w T).mulVec u) =
      pairing (liftRep m k w P) v u := by
  apply (pairing_isometry_iff _ _ _).mpr
  rw [map_liftRep, map_liftRep, ← rep_transpose, ← rep_mul, ← rep_mul,
    (pairing_isometry_iff _ _ _).mp h]

end ZilberPink.Coordinates.Twist
