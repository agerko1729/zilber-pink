import ZilberPink.MatchingLieSubobject
import ZilberPink.MatchingLieKernel
import ZilberPink.PointRealizationFull

/-!
# Recovering a full moving system from a matched pair

At a generic point of the sum, one projection embeds
the monodromy Lie algebra and the other surjects onto
the full source Lie algebra.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open HodgeSum

variable {A : ModelObj} (V W : WeightedVariation A.M 0) {z : A.X}

theorem exists_moving_representation_of_matches (hV : V.V.FullMonodromyLie A.smooth z)
    (h : ∀ x, (V.plus W).V.pointOrbitRank x = W.V.pointOrbitRank x) :
    ∃ (o : A.X) (E : V.V.MonodromySplit A.smooth o) (D : W.V.MonodromySplit A.smooth o),
      D.moving.variation.LocalHodgeRepresentation E.moving.variation := by
  let J := (V.plus W).V
  obtain ⟨o,_,hm⟩ := (J.group_isGreatest (whole A.X)).1
  obtain ⟨E⟩ := V.V.exists_monodromySplit_smooth A.smooth o
  obtain ⟨D⟩ := W.V.exists_monodromySplit_smooth A.smooth o
  obtain ⟨T⟩ := J.exists_monodromySplit_smooth A.smooth o
  let P := projLeft V.r W.r
  let Q := projRight V.r W.r
  have hw := V.weight.trans W.weight.symm
  have hQ : J.ChartQuotient W.V o o Q o :=
    ⟨J.covers o,W.V.covers o,V.V.directSum_compatible_right W.V hw (J.covers o)⟩
  have hi := hQ.injOn_monodromy_lie A.smooth hw hm (h o)
  have hL : J.LoopMap V.V o P.l := by
    intro γ
    rw [show (J.transportChange γ).l = _ from V.V.directSum_transport W.V hw γ]
    exact P.l_eq (project_left _ _)
  have hR : J.LoopMap W.V o Q.l := by
    intro γ
    rw [show (J.transportChange γ).l = _ from V.V.directSum_transport W.V hw γ]
    exact Q.l_eq (project_right _ _)
  exact ⟨o,E,D,(hR.moving_subobject_of_injOn hw hi T D).quotient.representation.trans
    (hL.moving_quotient_of_full rfl (hV.at_point o) T E).representation⟩

end ZilberPink.Coordinates.WeightedVariation
