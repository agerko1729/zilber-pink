import ZilberPink.BKUJointRestriction
import ZilberPink.BKUAnchorSimpleEnvelope

/-!
# When a positive-period restriction retains full moving rank
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    {Y : Subvariety B.X}

/-- Simplicity alone would retain monodromy. The orbit hypothesis
ensures that this accounts for all of the larger orbit dimension. -/
theorem restrictedMonodromyRank_whole_of_simple {z : B.X}
    (hs : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy z)))
    (hm : V.OrbitFromMonodromy) (hp : 0 < V.data.p Y)
    (he : V.data.a (hb.envelope Y) = V.data.a (whole B.X)) :
    V.restrictedMonodromyRank Y = V.data.a (whole B.X) := by
  let P := AnchorSpread.piece B Y
  let y := Classical.arbitrary P.B.X
  change (V.pullback P.regular).monodromyOrbitRank y = _
  rw [←hm.at_point (P.val y)]
  unfold monodromyOrbitRank
  exact congrArg (Filtered.rank (parabolicSpace V.label (V.H (P.val y) (P.val y))))
    (V.piece_monodromy_eq_of_simple hb hs hp he y)

theorem restrictedMonodromyRank_of_simple_envelope
    (T : Spread.OpenModel B hb (hb.envelope Y)) {z : T.obj.X}
    (hs : NoProperRationalIdeal (lieSpace ((V.pullback T.regular).rational_algebraicMonodromy z)))
    (hm : (V.pullback T.regular).OrbitFromMonodromy) (hp : 0 < V.data.p Y) :
    V.restrictedMonodromyRank Y = V.data.a (hb.envelope Y) := by
  obtain ⟨Z,_,hZ,he⟩ := T.exists_envelope_lift
  let W := V.pullback T.regular
  have ht : T.regular.imageClosure (whole T.obj.X) = hb.envelope Y := T.toSmoothPiece.image_of_whole
  have hq : 0 < W.data.p Z := by rwa [V.pullback_period T.regular B.smooth Z,hZ]
  have h := W.restrictedMonodromyRank_whole_of_simple T.stable hs hm hq (congrArg W.data.a he)
  rwa [V.pullback_restrictedMonodromyRank,(V.pullback_ranks T.regular B.smooth _).2,ht,hZ] at h

end
end ZilberPink.Coordinates.Variation
