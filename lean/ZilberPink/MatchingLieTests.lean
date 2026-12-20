import ZilberPink.MatchingLieCorrespondence
import ZilberPink.MatchingLieNonmeagre
import ZilberPink.ArithmeticMatchTests

/-!
# Equivalence of the two open matching tests

For a source with full monodromy Lie algebra, nonmeagre
matching with one arbitrary arithmetic target is equivalent
to nonmeagre matching with varying full arithmetic targets.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

namespace WeightedVariation

variable {A B : ModelObj} (V : WeightedVariation A.M 0) {z : A.X}
    (hV : V.V.FullMonodromyLie A.smooth z)

include hV

theorem nonmeagre_moving_matches (W : WeightedVariation B.M 0)
    {y : B.X} (E : W.V.MonodromySplit B.smooth y) (hn : ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W)) :
    ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints E.moving.weighted) := by
  obtain ⟨C,f,g,hf,hg,hd,hm⟩ := (V.nonmeagre_matches_iff_correspondence W).mp hn
  exact (V.nonmeagre_matches_iff_correspondence E.moving.weighted).mpr
    ⟨C,f,g,hf,hg,hd,V.moving_matches_of_correspondence W hf hg hV E hd hm⟩

theorem nonmeagre_arithmeticFullMatches_iff_fixed :
    ¬ IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches) ↔
    ∃ (B : ModelObj) (W : WeightedVariation B.M 0),
      B.M.StableOverAlgebraics ∧ ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W) := by
  rw [V.nonmeagre_arithmeticFullMatches_iff]
  constructor
  · rintro ⟨B,W,_,hb,_,hn⟩
    exact ⟨B,W,hb,hn⟩
  rintro ⟨B,W,hb,hn⟩
  let u := Classical.arbitrary B.X
  obtain ⟨E⟩ := W.V.exists_monodromySplit_smooth B.smooth u
  exact ⟨B,E.moving.weighted,u,hb,E.fullLie,V.nonmeagre_moving_matches hV W E hn⟩

theorem arithmeticFullMatches_of_loopRealization (R : V.V.MovingLoopRealization A.smooth) :
    V.arithmeticFullMatches = univ := by
  obtain ⟨W,y,hW,hm⟩ := V.exists_full_target_of_loopRealization hV R
  exact eq_univ_of_forall fun x => ⟨R.B,R.stable,W,y,hW,hm x⟩

end WeightedVariation

theorem ComplexAffineMatches.varying (h : ComplexAffineMatches) : VaryingArithmeticMatches := by
  intro d p hp hq A V z hf hr hm hd hi ha
  exact (V.nonmeagre_arithmeticFullMatches_iff_fixed hf).mpr (h d p hp hq V z hf hr hm hd hi ha)

theorem complexAffineMatches_iff_varying : ComplexAffineMatches ↔ VaryingArithmeticMatches :=
  ⟨ComplexAffineMatches.varying,VaryingArithmeticMatches.fixed⟩

theorem ComplexAffineRealizations.varying (h : ComplexAffineRealizations) : VaryingArithmeticMatches :=
  h.matches.varying

end
end ZilberPink.Coordinates
