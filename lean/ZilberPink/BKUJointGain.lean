import ZilberPink.BKUJointRestriction
import ZilberPink.BKUJointNormal

/-!
# The change of arithmetic envelope gain on adjoining a summand
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {r s : ℕ} (V : Variation B.M r) (W : Variation B.M s) (hw : V.weight = W.weight)
    (hb : B.M.StableOverAlgebraics) (Y : Subvariety B.X)
local notation "U" => V.directSum W hw

private theorem gain_on_whole (he : hb.envelope Y = whole B.X) :
    (U).data.a (whole B.X) - (U).data.a Y ≤ V.data.a (whole B.X) - V.data.a Y +
      (W.data.a (whole B.X) - W.restrictedMonodromyRank Y) := by
  let P := AnchorSpread.piece B Y
  let x := Classical.arbitrary P.B.X
  have hn := (U).genericGroup_normalizes_piece_of_envelope hb x (congrArg (U).data.a he)
  have h := V.directSum_normal_gain W hw P.regular x hn
  rw [((U).pullback_ranks P.regular B.smooth _).2, (V.pullback_ranks P.regular B.smooth _).2,
    P.image_of_whole] at h
  exact h

/-- Adjoining W costs at most its orbit dimension on the envelope minus
the filtered rank of its monodromy on Y. There is no arithmeticity
assumption on either variation or on Y. -/
theorem directSum_envelope_gain :
    (U).envelopeGain hb Y ≤ V.envelopeGain hb Y + (W.data.a (hb.envelope Y) - W.restrictedMonodromyRank Y) := by
  let T := envelopeModel hb Y
  obtain ⟨Z,_,hz,he⟩ := T.exists_envelope_lift
  have ht : T.regular.imageClosure (whole T.obj.X) = hb.envelope Y := T.toSmoothPiece.image_of_whole
  have h := (V.pullback T.regular).gain_on_whole (W.pullback T.regular) hw T.stable Z he
  change ((U).pullback T.regular).data.a _ - ((U).pullback T.regular).data.a _ ≤ _ at h
  rw [((U).pullback_ranks T.regular B.smooth _).2,((U).pullback_ranks T.regular B.smooth _).2,
    (V.pullback_ranks T.regular B.smooth _).2,(V.pullback_ranks T.regular B.smooth _).2,
    (W.pullback_ranks T.regular B.smooth _).2,W.pullback_restrictedMonodromyRank,ht,hz] at h
  exact h

theorem LocalHodgeRepresentation.gain_le_of_representation {V : Variation B.M r} {W : Variation B.M s}
    (h : V.LocalHodgeRepresentation W) : W.envelopeGain hb Y ≤ V.envelopeGain hb Y := by
  have hh := h.increment B.smooth (hb.le_envelope Y)
  unfold envelopeGain
  omega

theorem directSum_gain_sub_le :
    0 ≤ (U).envelopeGain hb Y - V.envelopeGain hb Y ∧
      (U).envelopeGain hb Y - V.envelopeGain hb Y ≤ W.data.a (hb.envelope Y) - W.data.p Y := by
  have h := V.directSum_envelope_gain W hw hb Y
  have h' : V.envelopeGain hb Y ≤ (U).envelopeGain hb Y :=
    (V.directSum_quotient_left W hw).representation.gain_le_of_representation hb Y
  have hp := (W.restrictedMonodromyRank_bounds Y).1
  omega

end
end ZilberPink.Coordinates.Variation
