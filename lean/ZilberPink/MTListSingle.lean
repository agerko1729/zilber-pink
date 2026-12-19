import ZilberPink.MTListSum

/-! # A singleton list in the original marking -/

namespace ZilberPink.Coordinates

variable {r : ℕ}

theorem HodgeSum.block_empty {R : Type*} [CommRing R] (A : Matrix (Fin r) (Fin r) R)
    (B : Matrix (Fin 0) (Fin 0) R) : HodgeSum.block A B = A := by
  ext i j
  exact HodgeSum.block_ll A B i j

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {w : ℤ}

theorem Variation.directSum_empty (V : Variation M r) (hw : V.weight = w) :
    V.directSum (emptyVariation M w) hw = V := by
  cases V
  unfold directSum
  congr 1
  · funext i
    exact Fin.append_left _ _ i
  · funext i
    exact Set.inter_univ _
  · funext i j x
    exact HodgeSum.block_empty _ _
  · funext i
    exact HodgeSum.block_empty _ _
  · funext i x
    exact HodgeSum.block_empty _ _

namespace WeightedVariation

@[simp] theorem plus_empty (U : WeightedVariation M w) : plus U (empty M w) = U := by
  obtain ⟨r, V, hw⟩ := U
  have he := V.directSum_empty hw
  unfold plus empty
  congr 1

@[simp] theorem sum_singleton (U : WeightedVariation M w) : sum [U] = U := plus_empty U

theorem quotient_of_mem {U : WeightedVariation M w} {L : List (WeightedVariation M w)} (h : U ∈ L) :
    (sum L).V.LocalHodgeQuotient U.V := by
  have he := quotient_of_sublist (List.singleton_sublist.mpr h)
  rwa [sum_singleton] at he

end WeightedVariation
end ZilberPink.Coordinates
