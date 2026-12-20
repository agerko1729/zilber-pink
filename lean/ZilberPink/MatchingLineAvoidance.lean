import ZilberPink.ArithmeticFullMatches
import ZilberPink.PointRealizationOpen

/-!
# Algebraic avoidance of all arithmetic matching targets

If the set of matches is meagre, it is contained in a
countable union of proper algebraic subvarieties. This
allows us to test meagreness on selected algebraic slices.
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

variable {A : ModelObj} (V : WeightedVariation A.M 0)

theorem WeightedVariation.arithmetic_matches_avoidance (h : IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches)) :
    ∃ S : Set (Subvariety A.X), S.Countable ∧ whole A.X ∉ S ∧ V.arithmeticFullMatches ⊆ locus S := by
  let H := ⋃ i, ⋃ r, V.fullMatchSets (ArithmeticBase.obj i) r
  letI : Countable H := (countable_iUnion fun _ => countable_iUnion fun _ =>
    (V.finite_fullMatchSets _ _).countable).to_subtype
  have he : V.arithmeticFullMatches = ⋃ T : H, T.val := by
    rw [V.arithmeticFullMatches_eq]
    ext x
    constructor
    · intro hx
      obtain ⟨i,W,z,hW,hm⟩ := mem_iUnion.mp hx
      have ht : V.matchedPoints W ∈ H := mem_iUnion₂.mpr ⟨i,W.r,W.V,W.weight,z,hW,rfl⟩
      exact mem_iUnion.mpr ⟨⟨_,ht⟩,hm⟩
    intro hx
    obtain ⟨⟨T,hT⟩,ht⟩ := mem_iUnion.mp hx
    obtain ⟨i,r,W,hw,z,hW,rfl⟩ := mem_iUnion₂.mp hT
    exact mem_iUnion.mpr ⟨i,⟨r,W,hw⟩,z,hW,ht⟩
  have hT (T : H) : ∃ S : Set (Subvariety A.X), S.Countable ∧ whole A.X ∉ S ∧ T.val ⊆ locus S := by
    have hm : IsMeagre (A.M.value ⁻¹' T.val) :=
      h.mono (preimage_mono (by rw [he]; exact subset_iUnion (fun T : H => T.val) T))
    obtain ⟨i,r,W,hw,z,hW,ht⟩ := mem_iUnion₂.mp T.property
    rw [← ht] at hm ⊢
    exact (V.matches_dichotomy _).resolve_left fun ho => (V.nonmeagre_matches_iff_open _).mpr ho hm
  choose S hc hn hs using hT
  refine ⟨⋃ T, S T,countable_iUnion hc,fun ht => ?_,fun x hx => ?_⟩
  · obtain ⟨T,hT⟩ := mem_iUnion.mp ht
    exact hn T hT
  rw [he] at hx
  obtain ⟨T,hx⟩ := mem_iUnion.mp hx
  obtain ⟨Y,hY,hy⟩ := mem_iUnion₂.mp (hs T hx)
  exact mem_iUnion₂.mpr ⟨Y,mem_iUnion.mpr ⟨T,hY⟩,hy⟩

theorem ModelObj.meagre_locus {S : Set (Subvariety A.X)} (hc : S.Countable) (hn : whole A.X ∉ S) :
    IsMeagre (A.M.value ⁻¹' locus S) := by
  unfold locus
  simp only [preimage_iUnion]
  exact isMeagre_biUnion hc fun _ he => ModelObj.meagre_of_proper fun hh => hn (hh ▸ he)

end
end ZilberPink.Coordinates
