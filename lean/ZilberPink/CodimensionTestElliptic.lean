import ZilberPink.CodimensionTestPowers
import ZilberPink.HeckeDivisorReduction

/-!
# Elliptic pointwise decompositions and bounded-codimension optima
-/

namespace ZilberPink.Legendre.HeckeDivisor

open Set Coordinates ModelObj Factors DisjointCusp
noncomputable section

def PointEllipticCodimension (d : ℕ) : Prop :=
  ∀ (A : ModelObj) (V : WeightedVariation A.M 1), PointDecomposable V → CodimensionTest.FiniteOptima V.V d

theorem pointEllipticCodimension_iff (d : ℕ) :
    PointEllipticCodimension d ↔ PointEllipticThrough d := by
  rw [pointEllipticThrough_iff]
  refine ⟨fun h => ?_,fun h _ _ hm => CodimensionTest.finite_of_matches h hm.matches_standard⟩
  let k := 2 * (d+1)
  exact (h _ (origin.joint line standard k) (standardParameters.power origin line k).pointDecomposable).inputs

theorem pointEllipticCodimension_one_iff :
    PointEllipticCodimension 1 ↔ ArithmeticTriples ∧ ArithmeticPairs :=
  (pointEllipticCodimension_iff 1).trans pointEllipticThrough_one_iff_arithmetic

theorem pointDivisors_iff_arithmetic :
    (∀ (A : ModelObj) (V : WeightedVariation A.M 1), PointDecomposable V →
      ∀ Y, (drops V Y).Finite) ↔ ArithmeticTriples ∧ ArithmeticPairs := by
  rw [← pointEllipticCodimension_one_iff]
  refine ⟨fun h A V hm => ?_,fun h A V hm => ?_⟩
  · exact CodimensionTest.inputs_iff_finite.mp ((CodimensionTest.inputs_one_iff_divisors V.V).mpr (h A V hm))
  exact (CodimensionTest.inputs_one_iff_divisors V.V).mp (h A V hm).inputs

variable {A : ModelObj} {k : ℕ} {U : Fin k → Variation A.M 2} (hU : ∀ i, (U i).IsElliptic)

theorem ellipticSum_divisors (h₃ : ArithmeticTriples) (h₄ : ArithmeticPairs) (Y : Subvariety A.X) :
    (drops (ellipticSum hU) Y).Finite :=
  pointDivisors_iff_arithmetic.mpr ⟨h₃,h₄⟩ A _ (pointDecomposable_ellipticSum hU) Y

end
end ZilberPink.Legendre.HeckeDivisor
