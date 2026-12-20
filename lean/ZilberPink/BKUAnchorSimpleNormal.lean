import ZilberPink.BKUAnchorSimpleEnvelope
import ZilberPink.BKUAnchorSimplePullback

/-!
# A proper monodromy ideal forced by failure of descent

Use nested smooth dense opens so that the two monodromy Lie
algebras can be compared in one marking. If the arithmetic
envelope raises the orbit dimension, it gives a strict
enlargement in which the smaller monodromy Lie algebra is a
proper ideal. This statement allows zero period dimension.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- On nested smooth dense pieces of Y and Z, the algebraic monodromy
Lie algebra of the piece of Y is a proper ideal of that of the piece
of Z, in every marking on the smaller piece. -/
def ProperMonodromyIdealIn (Y Z : Subvariety B.X) : Prop :=
  ∃ (T : SmoothPiece B Z) (R : Subvariety T.B.X), (R : Set T.B.X) = T.val ⁻¹' Y ∧
    T.regular.imageClosure R = Y ∧ ∃ P : SmoothPiece T.B R, ∀ y : P.B.X,
      let W := V.pullback T.regular
      let J := lieSpace ((W.pullback P.regular).rational_algebraicMonodromy y)
      let K := lieSpace (W.rational_algebraicMonodromy (P.val y))
      J < K ∧ ∀ A ∈ K, ∀ C ∈ J, A * C - C * A ∈ J

variable (hb : B.M.StableOverAlgebraics) {Y : Subvariety B.X}

theorem properMonodromyIdealIn_envelope (ha : V.data.a Y < V.data.a (hb.envelope Y)) :
    V.ProperMonodromyIdealIn Y (hb.envelope Y) := by
  let T := envelopeModel hb Y
  let W := V.pullback T.regular
  obtain ⟨R,hR,hi,he⟩ := T.exists_envelope_lift
  let P := AnchorSpread.piece T.obj R
  have ht : T.regular.imageClosure (whole T.obj.X) = hb.envelope Y := T.toSmoothPiece.image_of_whole
  have hr : (W.pullback P.regular).data.a (whole P.B.X) < W.data.a (whole T.obj.X) := by
    rwa [(W.pullback_ranks P.regular T.obj.smooth _).2,P.image_of_whole,
      (V.pullback_ranks T.regular B.smooth _).2,(V.pullback_ranks T.regular B.smooth _).2,hi,ht]
  refine ⟨T.toSmoothPiece,R,hR,hi,P,fun y => ⟨W.lie_monodromy_pullback_lt_of_domain_lt P.regular y hr,?_⟩⟩
  have hn := W.genericGroup_normalizes_piece_of_envelope T.stable y (congrArg W.data.a he)
  let H := (W.pullback P.regular).rational_algebraicMonodromy y
  have h := (W.lie_algebraicMonodromy_le T.obj.smooth (P.val y)).trans
    (lieSpace_mono (W.rational_genericGroup T.obj.smooth (P.val y))
      (rational_normalizer (GradingLie.rational_lie H)) hn)
  exact fun _ hA => lie_normalizer_iff.mp (h hA)

theorem domain_envelope_of_no_properMonodromyIdealIn
    (hn : ∀ Z : Subvariety B.X, Y < Z → ¬ V.ProperMonodromyIdealIn Y Z) :
    V.data.a (hb.envelope Y) = V.data.a Y := by
  have hle := hb.le_envelope Y
  refine le_antisymm (le_of_not_gt fun h => ?_) (V.domain_mono hle)
  have hlt : Y < hb.envelope Y := lt_of_le_of_ne hle fun he => h.ne (congrArg V.data.a he)
  exact hn _ hlt (V.properMonodromyIdealIn_envelope hb h)

include hb in
theorem pathSpecial_defined_of_no_properMonodromyIdealIn (hY : Y ∈ V.pathSpecial)
    (hn : ∀ Z : Subvariety B.X, Y < Z → ¬ V.ProperMonodromyIdealIn Y Z) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) :=
  (V.pathSpecial_defined_iff_envelope hb hY).mpr (V.domain_envelope_of_no_properMonodromyIdealIn hb hn)

end
end ZilberPink.Coordinates.Variation
