import ZilberPink.MatchingTensorFill
import ZilberPink.PointRealizationFactors
import ZilberPink.EllipticFactorFull

/-!
# One arithmetic match from an elliptic tensor decomposition at a single point

The auxiliary weight-one structure, its elliptic parameters
and the rational representation are point data. They need
not come from any system elsewhere on the complex base.
-/

namespace ZilberPink.Legendre.Factors

open Coordinates
noncomputable section
variable {A : ModelObj} (V : WeightedVariation A.M 0) {x : A.X} {n d : ℕ}
    {a : Fin n → ℤ} {Q : Matrix (Fin n) (Fin n) ℚ} {B : Mat n} (hB : Polarized 1 a Q B)
    {s : Fin d → ℂ} (D : Decomposition a B s)

include hB D in
theorem arithmetic_match_of_elliptic_representation {φ : Mat n → Mat V.r}
    (hf : RegularHom (pointGroup 1 a B) φ)
    (he : ∀ z ≠ 0, φ (torusOperator 1 a B z) = torusOperator V.V.weight V.V.label (V.V.H x x) z) :
    x ∈ V.arithmeticFullMatches := by
  let U : WeightedVariation A.M 1 := ⟨n,constantVariation A.M 1 a Q B hB,rfl⟩
  have h : U.V.ChartRepresentation V.V x x φ x := ⟨U.V.covers x,V.V.covers x,hf,he⟩
  obtain ⟨y,hy⟩ := Decomposition.exists_orbitMatch (V := U) (x := x) D
  exact WeightedVariation.arithmetic_match_of_filling (U := U) V _ (ModelObj.origin.power_stable line ModelObj.origin_stable stable_line d)
    ((standard_power_domain _ _).trans (standard_power_period _ _).symm).le hy h

include hB D in
theorem arithmetic_match_of_elliptic_tensor {t : ℕ} (T : TensorExpr n t) (P : RationalSubquotient t V.r)
    (he : ∀ z ≠ 0, P.Intertwines (T.action (torusOperator 1 a B z))
      (torusOperator V.V.weight V.V.label (V.V.H x x) z)) : x ∈ V.arithmeticFullMatches := by
  let U := constantVariation A.M 1 a Q B hB
  have h : U.ChartTensorSubquotient V.V x x T P x := ⟨U.covers x,V.V.covers x,he⟩
  exact arithmetic_match_of_elliptic_representation V hB D h.representation.2.2.1 h.representation.2.2.2

end
end ZilberPink.Legendre.Factors
