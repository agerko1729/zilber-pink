import ZilberPink.ComparisonGraphGerm
import ZilberPink.ComparisonGraphJoint
import ZilberPink.ComparisonAdjointCharacters

/-!
# Uniform height transfer with varying moving sources
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

variable {S B : ModelObj} {r s : ℕ} {W : Variation S.M s}
    {P : (r : ℕ) → Variation S.M r → Prop}

theorem Variation.exists_local_source (h : ¬ IsMeagre (S.M.value ⁻¹' {x | W.movingRepresentedAt P x})) :
    ∃ (r : ℕ) (V : Variation S.M r), P r V ∧ V.LocalHodgeRepresentation W := by
  obtain ⟨r,V,hv,hn⟩ := Variation.exists_fixed_source h
  exact ⟨r,V,hv,.of_nonmeagre hn⟩

theorem Variation.heightComparison_of_moving_representations (hS : S.M.StableOverAlgebraics)
    (h : ¬ IsMeagre (S.M.value ⁻¹' {x | W.movingRepresentedAt (fun _ V => V.HasHeightComparison) x})) :
    W.HasHeightComparison := by
  obtain ⟨_,_,hv,he⟩ := Variation.exists_local_source h
  exact he.heightComparison S.smooth hS hv

theorem Variation.heightPowers_of_moving_representations (hS : S.M.StableOverAlgebraics)
    (h : ¬ IsMeagre (S.M.value ⁻¹' {x | W.movingRepresentedAt (fun _ V => S.HeightPowers V.asWeighted) x})) :
    S.HeightPowers W.asWeighted := by
  obtain ⟨_,_,hv,he⟩ := Variation.exists_local_source h
  exact hv.representation hS he

namespace ModelObj

variable {w v : ℤ} {U : WeightedVariation S.M w} {D : WeightedVariation S.M v} {V : WeightedVariation B.M w}
    {hB : B.M.StableOverAlgebraics}

theorem ArithmeticPullbacks.heightPowers_of_nonmeagre (h : B.ArithmeticPullbacks V hB S U)
    (hS : S.M.StableOverAlgebraics) (hv : B.HeightPowers V)
    (he : ¬ IsMeagre (S.M.value ⁻¹' {x | U.V.RepresentsAt D.V x})) : S.HeightPowers D :=
  (h.heightPowers hS hv).of_nonmeagre hS he

end ModelObj
end
end ZilberPink.Coordinates
