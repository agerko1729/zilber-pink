import ZilberPink.BKUAnchorCentralizerRank
import ZilberPink.BKUAnchorCentralizerSplit
import ZilberPink.BKUAnchorMonodromy
import ZilberPink.BKUAnchorGain
import ZilberPink.SpinDimensionIndex

/-!
# A centralizer bound for the gain on taking an arithmetic envelope

Work in the marking of any point on the smooth piece of the
subvariety. Intersect the centralizer of the piece's monodromy Lie
algebra with the ambient generic Lie algebra. Its rank modulo the
flag stabilizer bounds the gain, after subtracting the contribution
already present in the generic Lie algebra of the piece.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    {Y : Subvariety B.X} (y : (AnchorSpread.piece B Y).B.X)

theorem domain_envelope_le_monodromy_sup_centralizer :
    let P := AnchorSpread.piece B Y
    let W := V.pullback P.regular
    let z := P.val y
    V.data.a (hb.envelope Y) ≤ Filtered.rank (parabolicSpace V.label (V.H z z))
      (lieSpace (W.rational_algebraicMonodromy y) ⊔
        (lieSpace (V.rational_genericGroup B.smooth z) ⊓ W.monodromyCentralizer y)) := by
  let P := AnchorSpread.piece B Y
  let W := V.pullback P.regular
  have hl : lieSpace (W.rational_algebraicMonodromy y) ≤
      lieSpace (V.rational_genericGroup B.smooth (P.val y)) :=
    (W.lie_algebraicMonodromy_le P.B.smooth y).trans
      (lieSpace_mono _ _ (V.pullback_genericGroup_le P.regular y))
  apply V.domain_piece_envelope_le_of_normalizes hb y
  exact fun _ hA hn => W.mem_monodromy_sup_centralizer P.B.smooth y hl hA hn

theorem domain_envelope_le_monodromy_add_centralizer :
    let P := AnchorSpread.piece B Y
    let W := V.pullback P.regular
    let z := P.val y
    let F := parabolicSpace V.label (V.H z z)
    V.data.a (hb.envelope Y) ≤ Filtered.rank F (lieSpace (W.rational_algebraicMonodromy y)) +
      Filtered.rank F (lieSpace (V.rational_genericGroup B.smooth z) ⊓ W.monodromyCentralizer y) :=
  (V.domain_envelope_le_monodromy_sup_centralizer hb y).trans (Filtered.rank_sup_le _ _ _)

/-- Modulo the filtration and the generic Lie algebra of the
piece, all gains come from its monodromy centralizer. -/
theorem envelopeGain_le_relative_centralizer :
    let P := AnchorSpread.piece B Y
    let W := V.pullback P.regular
    let z := P.val y
    let F := parabolicSpace V.label (V.H z z)
    V.envelopeGain hb Y ≤ Filtered.rank (lieSpace (W.rational_genericGroup P.B.smooth y) ⊔ F)
      (lieSpace (V.rational_genericGroup B.smooth z) ⊓ W.monodromyCentralizer y) := by
  let P := AnchorSpread.piece B Y
  let W := V.pullback P.regular
  let z := P.val y
  let F := parabolicSpace V.label (V.H z z)
  let H := lieSpace (W.rational_algebraicMonodromy y)
  let C := W.monodromyCentralizer y
  let L := lieSpace (W.rational_genericGroup P.B.smooth y)
  let G := lieSpace (V.rational_genericGroup B.smooth z)
  have hh : H ≤ L := W.lie_algebraicMonodromy_le P.B.smooth y
  have he : P.regular.imageClosure (whole P.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (P.val '' univ) = _
    rw [image_univ, P.closure_range]
  have hr : V.data.a Y = Filtered.rank F L := by
    calc
      _ = W.data.a (whole P.B.X) := by rw [(V.pullback_ranks P.regular B.smooth _).2, he]
      _ = Filtered.rank F L := W.domain_eq_generic_rank y
  have ha : V.data.a (hb.envelope Y) ≤ Filtered.rank F (H ⊔ (G ⊓ C)) :=
    V.domain_envelope_le_monodromy_sup_centralizer hb y
  change V.data.a (hb.envelope Y) - V.data.a Y ≤ Filtered.rank (L ⊔ F) (G ⊓ C)
  rw [hr, ← Filtered.rank_sup_sub_eq]
  exact sub_le_sub_right (ha.trans (Filtered.rank_mono F (sup_le_sup_right hh (G ⊓ C)))) _

/-- This difference discounts the commuting directions already
present on the subvariety. The mark need not maximize its rank. -/
theorem envelopeGain_le_centralizer_increment :
    let P := AnchorSpread.piece B Y
    let W := V.pullback P.regular
    let z := P.val y
    let F := parabolicSpace V.label (V.H z z)
    V.envelopeGain hb Y ≤
      Filtered.rank F (lieSpace (V.rational_genericGroup B.smooth z) ⊓ W.monodromyCentralizer y) -
      Filtered.rank F (lieSpace (W.rational_genericGroup P.B.smooth y) ⊓ W.monodromyCentralizer y) := by
  let P := AnchorSpread.piece B Y
  let W := V.pullback P.regular
  let z := P.val y
  let F := parabolicSpace V.label (V.H z z)
  let C := W.monodromyCentralizer y
  let L := lieSpace (W.rational_genericGroup P.B.smooth y)
  let G := lieSpace (V.rational_genericGroup B.smooth z)
  have hl : L ≤ G := lieSpace_mono _ _ (V.pullback_genericGroup_le P.regular y)
  have ha : V.envelopeGain hb Y ≤ Filtered.rank (L ⊔ F) (G ⊓ C) :=
    V.envelopeGain_le_relative_centralizer hb y
  rw [← Filtered.rank_sup_sub_eq] at ha
  exact ha.trans (Filtered.rank_sup_sub_le F C le_rfl hl)

theorem envelopeGain_le_centralizer :
    let P := AnchorSpread.piece B Y
    let z := P.val y
    V.envelopeGain hb Y ≤ Filtered.rank (parabolicSpace V.label (V.H z z))
      (lieSpace (V.rational_genericGroup B.smooth z) ⊓ (V.pullback P.regular).monodromyCentralizer y) :=
  (V.envelopeGain_le_centralizer_increment hb y).trans (sub_le_self _ (Filtered.rank_nonneg _ _))

end ZilberPink.Coordinates.Variation
