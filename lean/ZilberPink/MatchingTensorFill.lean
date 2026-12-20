import ZilberPink.MatchingTensorRank
import ZilberPink.MatchingLineTest

/-!
# Arithmetic matches from systems that fill their generic domain

A variation of arbitrary weight with equal generic period
and orbit dimensions has the same orbit ranks as its full
moving adjoint everywhere.
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

variable {A B : ModelObj} {r : ℕ}

theorem Variation.MonodromySplit.orbit_eq_of_filling {W : Variation B.M r} {y : B.X}
    (D : W.MonodromySplit B.smooth y) (hp : W.data.a (whole B.X) ≤ W.data.p (whole B.X)) :
    D.moving.variation.data.a = W.data.a := by
  have h := W.endSubsystem_representation B.smooth y D.moving
  have he := congrFun D.moving_period (whole B.X)
  have hl := D.moving.variation.period_le_domain (whole B.X)
  funext Y
  have hi := h.increment B.smooth (le_whole Y)
  have hu := h.orbit_le Y
  omega

namespace WeightedVariation

variable {w : ℤ} {U : WeightedVariation A.M w} (V : WeightedVariation A.M 0)
    (W : WeightedVariation B.M w) {x : A.X} {y : B.X}
    (hb : B.M.StableOverAlgebraics) (hp : W.V.data.a (whole B.X) ≤ W.V.data.p (whole B.X))

include hb hp in
theorem arithmetic_match_of_filling (hm : U.OrbitMatch W x y)
    {φ : Mat U.r → Mat V.r} (h : U.V.ChartRepresentation V.V x x φ x) :
    x ∈ V.arithmeticFullMatches := by
  letI := B.M.t1
  obtain ⟨D⟩ := W.V.exists_monodromySplit_smooth B.smooth y
  refine ⟨B,hb,D.moving.weighted,y,D.fullLie,y,?_⟩
  apply orbitMatch_of_represented_match V D.moving.weighted hm h (W.V.endSubsystem_representation B.smooth _ D.moving)
  change W.V.pointOrbitRank y = D.moving.variation.pointOrbitRank y
  rw [← W.V.domain_point,← D.moving.variation.domain_point]
  exact congrFun (D.orbit_eq_of_filling hp).symm _

include hb hp in
theorem arithmetic_match_of_tensor {t : ℕ} (T : TensorExpr W.r t) (P : RationalSubquotient t V.r)
    (he : ∀ z ≠ 0, P.Intertwines (T.action (torusOperator W.V.weight W.V.label (W.V.H y y) z))
      (torusOperator V.V.weight V.V.label (V.V.H x x) z)) : x ∈ V.arithmeticFullMatches := by
  let R : WeightedVariation A.M w := pullback (A.M.regular_const B.M y) W
  have ht : R.V.ChartTensorSubquotient V.V x x T P x := ⟨R.V.covers x,V.V.covers x,he⟩
  exact V.arithmetic_match_of_filling W hb hp (U := R) (W.orbitMatch_self y) ht.representation

theorem arithmetic_match_of_zero (hx : V.V.pointOrbitRank x = 0) : x ∈ V.arithmeticFullMatches := by
  let C := ModelObj.origin
  let z := Classical.arbitrary C.X
  let R : WeightedVariation C.M 0 := pullback (C.M.regular_const A.M x) V
  have hr : R.V.data.a (whole C.X) ≤ R.V.data.p (whole C.X) := by
    obtain ⟨u,_,hu⟩ := (R.V.domain_isGreatest (whole C.X)).1
    have he : R.V.pointOrbitRank u = 0 := hx
    rw [← hu,he]
    exact Int.natCast_nonneg _
  obtain ⟨φ,hφ⟩ := (Variation.LocalHodgeRepresentation.refl V.V).preferred x
  exact V.arithmetic_match_of_filling R ModelObj.origin_stable hr (U := V) (y := z) (V.orbitMatch_self x) hφ.self

end WeightedVariation
end
end ZilberPink.Coordinates
