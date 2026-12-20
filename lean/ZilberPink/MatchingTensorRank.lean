import ZilberPink.MatchingLieTests

/-!
# A match survives representations in another common weight

On the source only a representation at the stated point
is needed. The target change must preserve its orbit rank.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Function Set
noncomputable section

variable {A B : ModelObj} {w w' : ℤ}
    {U : WeightedVariation A.M w} (V : WeightedVariation A.M w')
    {W : WeightedVariation B.M w} (T : WeightedVariation B.M w') {x : A.X} {y : B.X}

theorem orbitMatch_of_represented_match (hm : U.OrbitMatch W x y)
    {φ : Mat U.r → Mat V.r} (h : U.V.ChartRepresentation V.V x x φ x)
    (hr : W.V.LocalHodgeRepresentation T.V) (he : W.V.pointOrbitRank y = T.V.pointOrbitRank y) :
    V.OrbitMatch T x y := by
  let P : WeightedVariation B.M w := pullback (B.M.regular_const A.M x) U
  let Q : WeightedVariation B.M w' := pullback (B.M.regular_const A.M x) V
  have hP : P.V.LocalHodgeRepresentation Q.V :=
    fun z => ⟨z,z,φ,B.M.near_of_forall z fun _ => h⟩
  have hJ : (P.plus W).V.LocalHodgeRepresentation (Q.plus T).V := representation_plus hP hr
  have hQ := (Q.V.directSum_quotient_right T.V (Q.weight.trans T.weight.symm)).representation
  have hu : (Q.plus T).V.pointOrbitRank y ≤ (P.plus W).V.pointOrbitRank y :=
    (hJ.preferred y).choose_spec.self.pointOrbitRank_le
  have ht : T.V.pointOrbitRank y ≤ (Q.plus T).V.pointOrbitRank y :=
    (hQ.preferred y).choose_spec.self.pointOrbitRank_le
  exact le_antisymm (hu.trans_eq (hm.trans he)) ht

end
end ZilberPink.Coordinates.WeightedVariation
