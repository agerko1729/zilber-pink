import ZilberPink.AMConstants
import ZilberPink.MMIdentification

/-!
# Transport of the adjoint embedding to a coefficient field

Its inverse may have denominators. Invertibility follows
by the determinant test after checking it over the complex numbers.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (B : D.moving.variation.MonodromySplit hs z)
    (K : Type*) [Field K] [CharZero K]

private theorem bijective_cast {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℤ)
    (h : Function.Bijective (A.map (Int.castRingHom ℂ)).mulVec) :
    Function.Bijective (A.map (Int.castRingHom K)).mulVec := by
  have he : l = k := by
    simpa using (LinearEquiv.ofBijective (A.map (Int.castRingHom ℂ)).mulVecLin h).finrank_eq
  subst l
  have hd : (A.map (Int.castRingHom ℂ)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp h.1)).ne_zero
  have hk : (A.map (Int.castRingHom K)).det ≠ 0 := by
    change ((Int.castRingHom ℂ).mapMatrix A).det ≠ 0 at hd
    change ((Int.castRingHom K).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det] at hd ⊢
    exact Int.cast_ne_zero.mpr (Int.cast_ne_zero.mp hd)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk)
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

noncomputable def adjointChange : Matrix (Fin B.s) (Fin D.s) ℤ := B.E.retract * D.E.structureMatrix

theorem adjointChange_complex : (D.adjointChange B).map (Int.castRingHom ℂ) = D.movingBracket B z := by
  rw [adjointChange, Matrix.map_mul, D.E.structureMatrix_complex, movingBracket,
    referenceTransport_self]
  exact (Matrix.mul_one _).symm

theorem adjointChange_entry : B.E.entry * D.adjointChange B = D.E.structureMatrix := by
  have h : (B.E.entry * D.adjointChange B).map (Int.castRingHom ℂ) =
      D.E.structureMatrix.map (Int.castRingHom ℂ) := by
    rw [Matrix.map_mul, D.adjointChange_complex, D.E.structureMatrix_complex]
    change B.E.A * D.movingBracket B z = _
    rw [D.movingBracket_eq, referenceTransport_self]
    exact Matrix.mul_one _
  exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)

noncomputable def adjointEquiv : (Fin D.s → K) ≃ₗ[K] (Fin B.s → K) :=
  LinearEquiv.ofBijective ((D.adjointChange B).map (Int.castRingHom K)).mulVecLin
    (bijective_cast K _ (by rw [D.adjointChange_complex]; exact D.movingBracket_bijective B z))

theorem adjointEquiv_apply (x : Fin D.s → K) :
    B.E.asMatrix K (D.adjointEquiv B K x) = D.E.adjointMap K x := by
  change unpack ((B.E.entry.map (Int.castRingHom K)).mulVec
    (((D.adjointChange B).map (Int.castRingHom K)).mulVec x)) = _
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, D.adjointChange_entry]
  rfl

end ZilberPink.Coordinates.Variation.MonodromySplit
