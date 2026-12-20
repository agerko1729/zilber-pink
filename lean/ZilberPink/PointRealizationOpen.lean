import ZilberPink.PointRealizationPair
import ZilberPink.PeriodRationalImageOpen

/-!
# Nonmeagre orbit matching is equivalent to matching on a Zariski open

There is a dichotomy for the projection of the rank-equality
locus. It contains a nonempty Zariski open, or it is contained
in a countable union of proper algebraic subvarieties.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set
noncomputable section

variable {A B : ModelObj} {w : ℤ} (V : WeightedVariation A.M w) (W : WeightedVariation B.M w)

private theorem target_rep :
    (V.externalPair W).V.LocalHodgeRepresentation (W.V.pullback (A.M.regular_snd B.M)) := by
  let C := A.product B
  let P : WeightedVariation C.M w := pullback (A.M.regular_fst B.M) V
  let Q : WeightedVariation C.M w := pullback (A.M.regular_snd B.M) W
  exact (P.V.directSum_quotient_right Q.V (P.weight.trans Q.weight.symm)).representation

theorem matches_dichotomy :
    (∃ U : Set A.X, IsOpen U ∧ U.Nonempty ∧ U ⊆ V.matchedPoints W) ∨
    ∃ S : Set (Subvariety A.X), S.Countable ∧ whole A.X ∉ S ∧ V.matchedPoints W ⊆ locus S := by
  let D := A.product B
  let hf : D.M.RegularInCharts A.M ProjectiveModel.Product.fst := A.M.regular_fst B.M
  let J := (V.externalPair W).V
  let Q : WeightedVariation D.M w := pullback (A.M.regular_snd B.M) W
  let H := {C ∈ J.data.special | J.data.a C = Q.V.data.a C}
  have hc : H.Countable := (J.countable_special_smooth D.smooth (J.closedTransported D.smooth)).mono
    (fun _ h => h.1)
  have hp : J.LocalHodgeRepresentation Q.V := V.target_rep W
  let S := hf.imageClosure '' H
  by_cases hs : whole A.X ∈ S
  · left
    obtain ⟨C,hC,he⟩ := hs
    obtain ⟨U,hU,hne,hu⟩ := hf.exists_open_in_image C
    rw [he,show (whole A.X : Set A.X) = univ from rfl,univ_inter] at hne hu
    refine ⟨U,hU,hne,?_⟩
    intro x hx
    obtain ⟨t,ht,rfl⟩ := hu hx
    exact ⟨t.snd,(hp.orbit_eq_iff_special (B := D) t).mpr ⟨C,hC.1,ht,hC.2⟩⟩
  refine Or.inr ⟨S,hc.image _,hs,?_⟩
  rintro x ⟨y,hy⟩
  obtain ⟨C,hC,hx,he⟩ := (hp.orbit_eq_iff_special (B := D) ⟨x,y⟩).mp hy
  exact mem_iUnion₂.mpr ⟨hf.imageClosure C,⟨C,⟨hC,he⟩,rfl⟩,subset_closure ⟨⟨x,y⟩,hx,rfl⟩⟩

theorem nonmeagre_matches_iff_open :
    ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W) ↔
      ∃ U : Set A.X, IsOpen U ∧ U.Nonempty ∧ U ⊆ V.matchedPoints W := by
  constructor
  · intro h
    rcases V.matches_dichotomy W with ho | ⟨S,hS,hn,hs⟩
    · exact ho
    exfalso
    apply h
    have hm : IsMeagre (⋃ C ∈ S, A.M.value ⁻¹' (C : Set A.X)) :=
      isMeagre_biUnion hS (fun C hC => ModelObj.meagre_of_proper fun he => hn (he ▸ hC))
    apply hm.mono
    intro x hx
    obtain ⟨C,hC,ht⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨C,hC,ht⟩
  rintro ⟨U,hU,⟨x,hx⟩,hs⟩ hm
  letI := A.M.locallyCompactSpace_points
  exact not_isMeagre_of_isOpen (hU.preimage A.M.continuous_value) ⟨A.M.point x,hx⟩ (hm.mono (preimage_mono hs))

end
end ZilberPink.Coordinates.WeightedVariation
