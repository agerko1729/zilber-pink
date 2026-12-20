import ZilberPink.PairLossMarked

/-!
# Subadditivity for orbit drops

The sum of the two derived ideals can only gain
filtered rank from a generic point of a subvariety
to a nearby generic point of a larger subvariety.
No regularity of either subvariety is needed.
-/

namespace ZilberPink.Coordinates.PairLoss

open Set PairGain WeightedVariation MovingField
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V T : WeightedVariation B.M w) {Z Y : Subvariety B.X} {x y : B.X}

def loss (Z Y : Subvariety B.X) : ℤ := U.V.data.a Y - U.V.data.a Z

theorem loss_le (h : Z ≤ Y) (hv : V.V.LocalHodgeRepresentation U.V) : loss U Z Y ≤ loss V Z Y := by
  have hi := hv.increment B.smooth h
  unfold loss
  omega

private def surplus (Y : Subvariety B.X) : ℤ :=
  (U.plus V).V.data.a Y - V.V.data.a Y + ((U.plus T).V.data.a Y - T.V.data.a Y) -
    ((U.plus (V.plus T)).V.data.a Y - (V.plus T).V.data.a Y)

private theorem surplus_eq (hy : y ∈ (Y : Set B.X)) (h : y ∈ (U.plus (V.plus T)).V.patch x)
    (he : (U.plus (V.plus T)).V.pointOrbitRank y = (U.plus (V.plus T)).V.data.a Y) :
    surplus U V T Y = Filtered.rank (parabolicSpace U.V.label (U.V.H x y))
      (markedRestriction U V ⟨h.1,h.2.1⟩ ⊔ markedRestriction U T ⟨h.1,h.2.2⟩) := by
  have hi := chart_identity U V T h
  have hl := left U (V.plus T)
  have hr := right U (V.plus T)
  have ht := (representation_pair hl (hr.trans (left V T))).max_of_max B.smooth hy he
  have hk := (representation_pair hl (hr.trans (right V T))).max_of_max B.smooth hy he
  have hc := hr.max_of_max B.smooth hy he
  rw [he,hc,ht,hk,(left V T).max_of_max B.smooth hy hc,(right V T).max_of_max B.smooth hy hc] at hi
  unfold surplus
  omega

private theorem surplus_mono (h : Z ≤ Y) : surplus U V T Z ≤ surplus U V T Y := by
  let W := (U.plus (V.plus T)).V
  obtain ⟨x,hx,he⟩ := (W.domain_isGreatest Z).1
  let K := restriction U V x ⊔ restriction U T x
  have hp : B.M.Near x (W.ChartProjection W x x (MTQuotient.identity _).l) := by
    apply (W.openPatch x x (W.covers x)).mono
    intro y hy
    exact (show W.ChartQuotient W x x (MTQuotient.identity _) y from
      ⟨hy,hy,MTQuotient.identity_compatible _ _ _⟩).projection rfl
  obtain ⟨z,hz,hxz,_,hnear⟩ := Variation.exists_generic_projection B.smooth (h hx) hp
  obtain ⟨y,hy,hi,_,hr,hl,hm,_⟩ := hnear _ (U.V.near_filtered_rank_ge B.smooth (U.V.covers x) K)
  have hh : W.pointLieSpace x ≤ W.chartLieSpace hi := by
    rw [hl]
    exact lieSpace_mono (W.markedGroup_rational (W.covers x)) (W.markedGroup_rational hz) hxz
  rw [surplus_eq U V T hx (W.covers x) he,surplus_eq U V T hy hi hm]
  exact hr.trans (Filtered.rank_mono _ (joint_restriction_le U V T hi hh))

theorem subadditive (h : Z ≤ Y) :
    loss (U.plus (V.plus T)) Z Y - loss (V.plus T) Z Y ≤
      (loss (U.plus V) Z Y - loss V Z Y) + (loss (U.plus T) Z Y - loss T Z Y) := by
  have hs := surplus_mono U V T h
  unfold surplus at hs
  unfold loss
  omega

end
end ZilberPink.Coordinates.PairLoss
