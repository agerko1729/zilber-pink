import Mathlib.LinearAlgebra.Matrix.PosDef
import ZilberPink.TSRestriction

/-!
# Rational left and right inverses

The inverses used to write a subquotient representation
exist by full rank. They need not be maps of Hodge structures.
-/

namespace ZilberPink.Coordinates.MTQuotient

open scoped ComplexOrder

variable {s t : ℕ}

theorem exists_of_injective (A : Matrix (Fin s) (Fin t) ℂ)
    (hr : ∀ σ : ℂ ≃+* ℂ, A.map σ = A) (hi : Function.Injective A.mulVec) :
    ∃ P : MTQuotient s t, P.sectionMap = A := by
  have he : A.conjTranspose = A.transpose := by
    ext i j
    obtain ⟨q, hq⟩ := rational_of_fixed (fun σ => congrFun (congrFun (hr σ) j) i)
    simp [← hq]
  let K := A.transpose * A
  have hk : IsUnit K.det := by
    have hh := (Matrix.PosDef.conjTranspose_mul_self A hi).isUnit
    rw [he] at hh
    exact (Matrix.isUnit_iff_isUnit_det _).mp hh
  have ht (σ : ℂ ≃+* ℂ) : A.transpose.map σ = A.transpose := congrArg Matrix.transpose (hr σ)
  have hd (σ : ℂ ≃+* ℂ) : K.map σ = K := by simp only [K, Matrix.map_mul, hr, ht]
  refine ⟨⟨K⁻¹ * A.transpose, A, ?_, ?_, hr⟩, rfl⟩
  · rw [Matrix.mul_assoc]
    exact K.nonsing_inv_mul hk
  · intro σ
    have h : K⁻¹.map σ = (K.map σ)⁻¹ := EndHodge.map_inv σ.toRingHom hk.ne_zero
    rw [Matrix.map_mul, h, hd, ht]

theorem exists_of_surjective (A : Matrix (Fin t) (Fin s) ℂ)
    (hr : ∀ σ : ℂ ≃+* ℂ, A.map σ = A) (ho : Function.Surjective A.mulVec) :
    ∃ P : MTQuotient s t, P.q = A := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp ho
  have hi : Function.Injective A.transpose.mulVec := by
    intro v u h
    have he := congrArg B.transpose.mulVec h
    simpa only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hB, Matrix.transpose_one,
      Matrix.one_mulVec] using he
  obtain ⟨P, hP⟩ := exists_of_injective A.transpose (fun σ => congrArg Matrix.transpose (hr σ)) hi
  exact ⟨P.dual, congrArg Matrix.transpose hP⟩

end ZilberPink.Coordinates.MTQuotient
