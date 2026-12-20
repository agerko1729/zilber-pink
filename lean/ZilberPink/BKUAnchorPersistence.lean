import ZilberPink.BKUAnchorImages
import ZilberPink.BKUAnchorNormMoving
import ZilberPink.BKUAnchorGerm

/-!
# Propagating Hodge classes from a single point of a closed input
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

variable (hb : B.M.StableOverAlgebraics) {Y : Subvariety B.X} {x : B.X}
    (hx : x ∈ (Y : Set B.X)) {p : ℤ} {u : Vec r}

include hx in
/-- The mark lies on the smooth open part. The point controlling the
limit of the norms may be singular on the original subvariety. -/
theorem near_piece_envelope_of_point
    (h : B.M.Near x (fun t => t ∈ (hb.envelope (ZilberPink.point x) : Set B.X) →
      ∀ w, Tensor.IntegralVec w → w ∈ piece V.label (V.H x x) p → w ∈ piece V.label (V.H x t) p))
    (y : (AnchorSpread.piece B Y).B.X)
    (hu : ∀ i, ∃ q : ℚ, (q:ℂ) = u i)
    (ho : (V.pullback (AnchorSpread.piece B Y).regular).FiniteMonodromyOrbit y u)
    (hy : u ∈ piece V.label (V.H ((AnchorSpread.piece B Y).val y) ((AnchorSpread.piece B Y).val y)) p) :
    let z := (AnchorSpread.piece B Y).val y
    B.M.Near z (fun t => t ∈ (hb.envelope (ZilberPink.point z) : Set B.X) → u ∈ piece V.label (V.H z t) p) := by
  let z := (AnchorSpread.piece B Y).val y
  obtain ⟨H,hH,hn⟩ := V.near_piece_of_moving_anchor_rational x hu hy
  have hg := V.near_conjugate_orbit hb Y y ho (hH.and h)
  apply V.near_piece_of_conjugates hb z p u
  refine (hg.and hn).mono ?_
  rintro t ⟨ht,hn⟩ hc
  obtain ⟨σ,ht',b,_,⟨hh,hv⟩,he,hm⟩ := ht hc
  let Q := AnchorSpread.piece B (subvarietyAction (hb.act σ) Y)
  have ha := hb.mapsTo_envelope (ZilberPink.point x) σ (hb.le_envelope _ (mem_singleton x))
  refine hn ht' Q.B Q.val Q.regular b he _ hh (hv ha) ?_ hm
  have hq := AnchorSpread.mem_closure_range Q (x:=hb.act σ x) ⟨x,hx,rfl⟩
  exact closure_mono (by rintro _ ⟨v,rfl⟩;exact ⟨Q.B.M.value v,rfl⟩) hq
end Variation

end
end ZilberPink.Coordinates
