import ZilberPink.SplitCharactersMatrix
import ZilberPink.HorizontalCoverBetti

/-!
# The integral trace orbit criterion for arbitrary variations

No moving quotient or filtration on the total space is needed
for this criterion about representations of the classical groups.
-/

namespace ZilberPink.Coordinates

open Arithmetic Function

variable {A : ModelObj} {z : A.X} (D : FaithfulSpread A z) {r : ℕ} (V : Variation A.M r)

namespace FaithfulSpread

def HasPrimitiveInclusion : Prop :=
  ∃ (k : ℕ) (ρ : D.total →* Square ℤ k) (X : Matrix (Fin k) (Fin r) ℤ) (P : Matrix (Fin r) (Fin k) ℤ),
    P * X = 1 ∧ ∀ n, ρ (D.toPointedSpread.fiberLoops n) * X = X * V.integerPiMatrices z n

theorem integral_of_primitive (h : D.HasPrimitiveInclusion V) : D.HasIntegralInclusion V := by
  obtain ⟨k,ρ,X,P,he,h⟩ := h
  refine ⟨k,ρ,X,?_,h⟩
  let a := Int.castRingHom ℂ
  have hp : P.map a * X.map a = 1 := by rw [← Matrix.map_mul,he]; simp
  apply LeftInverse.injective (g := (P.map a).mulVec)
  intro x
  rw [Matrix.mulVec_mulVec,hp,Matrix.one_mulVec]

theorem finite_iff_primitive : D.FiniteTraceOrbit V ↔ D.HasPrimitiveInclusion V := by
  constructor
  · intro h
    exact D.splitExact.exists_primitive_inclusion (V.integerPiMatrices z) (V.piMatrices (A.M.point z))
      (V.integerPiMatrices_cast z) (V.piMatrices_separates z) ((D.finite_iff_complex V).mp h)
  exact fun h => D.finite_of_complex_inclusion V (D.complex_of_integral_inclusion V (D.integral_of_primitive V h))

theorem finite_iff_integral : D.FiniteTraceOrbit V ↔ D.HasIntegralInclusion V :=
  ⟨fun h => D.integral_of_primitive V ((D.finite_iff_primitive V).mp h),
    fun h => D.finite_of_complex_inclusion V (D.complex_of_integral_inclusion V h)⟩

theorem finite_iff_betti : D.FiniteTraceOrbit V ↔ D.HasComplexInclusion V :=
  ⟨fun h => D.complex_of_integral_inclusion V ((D.finite_iff_integral V).mp h),D.finite_of_complex_inclusion V⟩

end FaithfulSpread

theorem Variation.finite_spread_iff_stableBetti (h : Nonempty (FaithfulSpread A z)) :
    (∃ D : FaithfulSpread A z, D.FiniteTraceOrbit V) ↔ V.StableBetti z := by
  constructor
  · rintro ⟨D,hD⟩
    exact ⟨D.S,D.stableS,D.i,D.regular_i,(D.finite_iff_betti V).mp hD⟩
  exact V.exists_finite_spread h

end ZilberPink.Coordinates
