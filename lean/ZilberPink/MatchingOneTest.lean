import ZilberPink.MatchingLineConclusion

/-!
# A single matching point on each punctured line

The target system is required to have full monodromy
Lie algebra. Its base may have any dimension.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

def OneArithmeticMatch : Prop :=
  ∀ (p : PrimeChart.Pol 1) (hp : p ≠ 0),
    ¬ PrimeChart.ArithmeticProjection.Algebraic p →
    let A := AffinePrincipal.obj p hp
    ∀ (V : WeightedVariation A.M 0) (z : A.X), V.V.FullMonodromyLie A.smooth z →
      4 ≤ V.r → (∀ x, V.V.monodromyDimension x = V.r) →
      V.V.data.p (whole A.X) = 1 → 1 < V.V.data.a (whole A.X) →
      V.arithmeticFullMatches.Nonempty

theorem ComplexLineMatches.one (h : ComplexLineMatches) : OneArithmeticMatch := by
  intro p hp _ A V z hF hr hm hd ha
  by_contra hn
  have ht := h.full p hp V z hF hr hm hd ha
  rw [not_nonempty_iff_eq_empty.mp hn,preimage_empty] at ht
  exact ht IsMeagre.empty

theorem OneArithmeticMatch.nonempty (h : OneArithmeticMatch) (p : PrimeChart.Pol 1) (hp : p ≠ 0) :
    let A := AffinePrincipal.obj p hp
    ∀ (V : WeightedVariation A.M 0) (z : A.X), V.V.FullMonodromyLie A.smooth z →
      4 ≤ V.r → (∀ x, V.V.monodromyDimension x = V.r) →
      V.V.data.p (whole A.X) = 1 → 1 < V.V.data.a (whole A.X) →
      V.arithmeticFullMatches.Nonempty := by
  intro A V z hF hr hm hd ha
  by_cases hb : PrimeChart.ArithmeticProjection.Algebraic p
  · exact ⟨z,A,AffinePrincipal.stable p hb hp,V,z,hF,z,V.orbitMatch_self z⟩
  exact h p hp hb V z hF hr hm hd ha

theorem WeightedVariation.countable_matches_of_meagre {A : ModelObj} (V : WeightedVariation A.M 0)
    (hd : sdim (whole A.X) ≤ 1) (hn : IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches)) :
    V.arithmeticFullMatches.Countable := by
  obtain ⟨S,hS,hs,he⟩ := V.arithmetic_matches_avoidance hn
  apply Countable.mono he
  apply hS.biUnion
  intro Z hZ
  letI := A.M.t1
  obtain ⟨x,rfl⟩ := eq_point_of_lt_curve A.smooth.1 hd (Z := Z) (fun h => hs (h ▸ hZ))
  exact countable_singleton x

end
end ZilberPink.Coordinates
