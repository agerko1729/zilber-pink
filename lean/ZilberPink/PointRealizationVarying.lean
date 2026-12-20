import ZilberPink.PointRealizationTrace

/-!
# Allowing the arithmetic target variation to vary at each point

At fixed rank, a fixed target base has finitely many loop
characters. Among weight-zero systems with full monodromy
each character gives just one set of matched points.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set
noncomputable section

variable {A : ModelObj} (V : WeightedVariation A.M 0) (B : ModelObj)

def fullMatchSets (r : ℕ) : Set (Set A.X) :=
  {S | ∃ (W : Variation B.M r) (hw : W.weight = 0) (z : B.X),
    W.FullMonodromyLie B.smooth z ∧ V.matchedPoints ⟨r,W,hw⟩ = S}

theorem finite_fullMatchSets (r : ℕ) : (V.fullMatchSets B r).Finite := by
  let z := Classical.arbitrary B.X
  let e := Homeomorph.refl B.M.Points
  let b := B.M.point z
  let T := {W : Variation B.M r | W.weight = 0 ∧ W.FullMonodromyLie B.smooth z}
  obtain ⟨S,hS,hg⟩ := B.M.finite_alphabet B.smooth b
  obtain ⟨L,hL,he⟩ := TraceBound.finite_representatives B.smooth e b r hS hg T
  let F : ↥L → WeightedVariation B.M 0 := fun W => ⟨r,W.val,(hL W.property).1⟩
  apply (finite_range (fun W : ↥L => V.matchedPoints (F W))).subset
  rintro _ ⟨U,hw,a,hU,rfl⟩
  obtain ⟨W,hW,ht⟩ := he U ⟨hw,hU.at_point z⟩
  have hu := U.equalLoopTraces_of_pointed W e b ht
  refine ⟨⟨W,hW⟩,Set.ext fun x => ?_⟩
  exact exists_congr fun y => (V.orbitMatch_iff_of_full_trace ⟨r,U,hw⟩ (F ⟨W,hW⟩)
    (hU.at_point z) (hL hW).2 hu x y).symm

/-- The choice of target variation, rank, basepoint and
matching point is existential at each source point. -/
def fullMatchPoints : Set A.X :=
  {x | ∃ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z ∧ x ∈ V.matchedPoints W}

theorem exists_full_matches {I : Type*} [Countable I] (D : I → ModelObj)
    (hn : ¬ IsMeagre (A.M.value ⁻¹' (⋃ i, V.fullMatchPoints (D i)))) :
    ∃ (i : I) (W : WeightedVariation (D i).M 0) (z : (D i).X),
      W.V.FullMonodromyLie (D i).smooth z ∧ ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W) := by
  by_contra! hh
  apply hn
  rw [preimage_iUnion]
  apply isMeagre_iUnion
  intro i
  let S := ⋃ r, V.fullMatchSets (D i) r
  have hc : S.Countable := countable_iUnion fun r => (V.finite_fullMatchSets (D i) r).countable
  have hm : IsMeagre (⋃ T ∈ S, A.M.value ⁻¹' T) := by
    apply isMeagre_biUnion hc
    intro T hT
    obtain ⟨r,W,hw,z,hz,rfl⟩ := mem_iUnion.mp hT
    exact hh i ⟨r,W,hw⟩ z hz
  apply hm.mono
  rintro x ⟨W,z,hz,hx⟩
  exact mem_iUnion₂.mpr ⟨V.matchedPoints W,mem_iUnion.mpr ⟨W.r,W.V,W.weight,z,hz,rfl⟩,hx⟩

end
end ZilberPink.Coordinates.WeightedVariation
