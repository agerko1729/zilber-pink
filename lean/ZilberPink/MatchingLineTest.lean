import ZilberPink.MatchingLieTests

/-!
# The open realization question on punctured affine lines

Only nonmeagre matching is required, with one fixed variation
on a stable base of arbitrary dimension. The target itself
need not be a punctured line.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

def ComplexLineMatches : Prop :=
  ∀ (p : PrimeChart.Pol 1) (hp : p ≠ 0),
    ¬ PrimeChart.ArithmeticProjection.Algebraic p →
    let A := AffinePrincipal.obj p hp
    ∀ (V : WeightedVariation A.M 0) (z : A.X), V.V.FullMonodromyLie A.smooth z →
      4 ≤ V.r → (∀ x, V.V.monodromyDimension x = V.r) →
      V.V.data.p (whole A.X) = 1 → 1 < V.V.data.a (whole A.X) →
      ∃ (B : ModelObj) (W : WeightedVariation B.M 0),
        B.M.StableOverAlgebraics ∧ ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W)

theorem ComplexAffineMatches.line (h : ComplexAffineMatches) : ComplexLineMatches := by
  intro p hp hn A V z hF hr hm hd ha
  exact h 1 p hp hn V z hF hr hm Nat.zero_lt_one hd ha

theorem WeightedVariation.orbitMatch_self {A : ModelObj} {w : ℤ} (V : WeightedVariation A.M w) (x : A.X) :
    V.OrbitMatch V x x := by
  obtain ⟨φ,hφ⟩ := (Variation.LocalHodgeRepresentation.refl V.V).preferred x
  exact V.orbitMatch_of_representation V hφ.self.2.2.1 hφ.self.2.2.2

theorem ComplexLineMatches.full (h : ComplexLineMatches) (p : PrimeChart.Pol 1) (hp : p ≠ 0) :
    let A := AffinePrincipal.obj p hp
    ∀ (V : WeightedVariation A.M 0) (z : A.X), V.V.FullMonodromyLie A.smooth z →
      4 ≤ V.r → (∀ x, V.V.monodromyDimension x = V.r) →
      V.V.data.p (whole A.X) = 1 → 1 < V.V.data.a (whole A.X) →
      ¬ IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches) := by
  intro A V z hF hr hm hd ha
  apply (V.nonmeagre_arithmeticFullMatches_iff_fixed hF).mpr
  by_cases hb : PrimeChart.ArithmeticProjection.Algebraic p
  · exact ⟨A,V,AffinePrincipal.stable p hb hp,V.nonmeagre_matches_of_forall V fun x => ⟨x,V.orbitMatch_self x⟩⟩
  exact h p hp hb V z hF hr hm hd ha

end
end ZilberPink.Coordinates
