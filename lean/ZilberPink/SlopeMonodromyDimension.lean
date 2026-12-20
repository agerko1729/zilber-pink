import ZilberPink.SlopeMonodromyWhole
import ZilberPink.SlopeMonodromyRestriction

/-!
# The orbit dimension on a smooth piece and the vanishing of the slope
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

theorem slope_piece_moving {Y : Subvariety B.X} (P : SmoothPiece B Y)
    {z : P.B.X} (D : (pullback P.regular W).V.MonodromySplit P.B.smooth z) :
    slope W Y = D.moving.variation.data.a (whole P.B.X) :=
  (slope_piece W P).trans (slope_whole _ D)

theorem slope_zero_of_period_zero (hp : W.V.data.p (whole B.X) = 0) {S : Set B.X} (hs : S.Nonempty) :
    slope W S = 0 := by
  have h (L : List B.X) : W.V.LocalHodgeRepresentation (samples W L).V := by
    induction L with
    | nil => exact representation_empty _ _
    | cons x L ih => exact representation_pair ih (W.quotient_freeze_of_period_zero B.smooth hp x).representation
  apply le_antisymm _ (slope_nonneg W S hs)
  by_contra! hu
  let n := (W.V.data.a (whole B.X)).toNat + 1
  obtain ⟨L,_,_,hL⟩ := (slope_iff_lists W S hs 1).mp (by omega) n
  have ht := (h L).orbit_le (whole B.X)
  rw [samples_domain] at ht
  omega

theorem slope_zero_iff (Y : Subvariety B.X) : slope W Y = 0 ↔ W.V.data.p Y = 0 := by
  constructor
  · intro h
    exact le_antisymm ((period_le_slope W Y).trans_eq h) (Int.natCast_nonneg _)
  intro h
  obtain ⟨P⟩ := B.exists_smoothPiece Y
  rw [slope_piece W P]
  apply slope_zero_of_period_zero _ _ univ_nonempty
  have he : P.regular.imageClosure (whole P.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (P.val '' univ) = (Y : Set B.X)
    rw [image_univ,P.closure_range]
  exact (W.V.pullback_period P.regular B.smooth _).trans (he.symm ▸ h)

end
end ZilberPink.Coordinates.JointGrowth
