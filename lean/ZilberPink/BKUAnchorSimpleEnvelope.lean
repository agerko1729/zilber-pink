import ZilberPink.BKUAnchorSimpleRational
import ZilberPink.ArithmeticProjectionStratum
import ZilberPink.RationalSweepPiece

/-!
# Testing simplicity on the arithmetic envelope

An invariant smooth open of the arithmetic envelope meets the
given subvariety. On that open the restricted subvariety has the
whole open as its arithmetic envelope. Consequently, simplicity
there implies descent of a positive-period special subvariety,
without any maximality assumption in the original base.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {Y : Subvariety B.X}

theorem Spread.OpenModel.exists_envelope_lift (T : Spread.OpenModel B hb (hb.envelope Y)) :
    ∃ Z : Subvariety T.obj.X, (Z : Set T.obj.X) = T.val ⁻¹' Y ∧ T.regular.imageClosure Z = Y ∧
      T.stable.envelope Z = whole T.obj.X := by
  let P := T.toSmoothPiece
  have hi (σ : ArithmeticAut) : MapsTo (hb.act σ) (range P.val) (range P.val) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨T.stable.act σ t,T.act_val σ t⟩
  obtain ⟨Z,hZ,he⟩ := RationalSweep.exists_lift P (hb.le_envelope Y) (meets_envelope_piece hb Y P hi)
  refine ⟨Z,hZ,he,?_⟩
  have he' : T.regular.imageClosure Z = Y := he
  have ht : T.regular.imageClosure (T.stable.envelope Z) = hb.envelope Y := by
    rw [T.regular.imageClosure_envelope T.stable hb T.act_val,he']
  apply SetLike.coe_injective
  change (T.stable.envelope Z : Set T.obj.X) = univ
  rw [← Graph.preimage_closure_image T.same.isEmbedding (T.stable.envelope Z).isClosed]
  change T.val ⁻¹' (T.regular.imageClosure (T.stable.envelope Z) : Set B.X) = univ
  rw [ht]
  exact eq_univ_of_forall fun x => x.property.2

namespace Variation

variable {r : ℕ} (V : Variation B.M r) (T : Spread.OpenModel B hb (hb.envelope Y)) {z : T.obj.X}
    (hs : NoProperRationalIdeal (lieSpace ((V.pullback T.regular).rational_algebraicMonodromy z)))

include hs in
theorem domain_envelope_of_simple (hp : 0 < V.data.p Y) : V.data.a (hb.envelope Y) = V.data.a Y := by
  let W := V.pullback T.regular
  obtain ⟨Z,_,hZ,he⟩ := T.exists_envelope_lift
  have hp' : 0 < W.data.p Z := by rwa [V.pullback_period T.regular B.smooth Z,hZ]
  have ha := (W.domain_eq_whole_of_simple T.stable hs hp' (congrArg W.data.a he)).symm
  have ht : T.regular.imageClosure (whole T.obj.X) = hb.envelope Y := T.toSmoothPiece.image_of_whole
  rwa [(V.pullback_ranks T.regular B.smooth _).2,(V.pullback_ranks T.regular B.smooth _).2,ht,hZ] at ha

include hs in
theorem pathSpecial_defined_of_simple_envelope (hY : Y ∈ V.pathSpecial) (hp : 0 < V.data.p Y) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) :=
  (V.pathSpecial_defined_iff_envelope hb hY).mpr (V.domain_envelope_of_simple T hs hp)

end Variation
end
end ZilberPink.Coordinates
