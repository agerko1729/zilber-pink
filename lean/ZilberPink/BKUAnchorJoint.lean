import ZilberPink.BKUAnchorImages
import ZilberPink.BKUAnchorGraph
import ZilberPink.BKUAnchorTransition
import ZilberPink.SPArithmetic

/-!
# Comparing the Hodge tori at simultaneous conjugates of two points
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

variable (hb : B.M.StableOverAlgebraics) {Y : Subvariety B.X} {x : B.X}
    (hx : x ∈ (Y : Set B.X)) (y : (AnchorSpread.piece B Y).B.X) {u : Vec r}

include hx in
theorem near_joint_graph (ho : (V.pullback (AnchorSpread.piece B Y).regular).FiniteMonodromyOrbit y u) :
    let z := (AnchorSpread.piece B Y).val y
    let a : (B.product B).X := ⟨z,x⟩
    let hc := B.M.stableOverAlgebraics_segre B.M hb hb
    (B.product B).M.Near a (fun q => (∃ σ, hc.act σ a = q) →
      q.fst ∈ V.patch z → q.snd ∈ V.patch x → V.AnchorGraph z q.fst x q.snd u) := by
  let z := (AnchorSpread.piece B Y).val y
  let a : (B.product B).X := ⟨z,x⟩
  let hc := B.M.stableOverAlgebraics_segre B.M hb hb
  have hn := V.near_conjugate_joint (A:=B.product B) hb Y y ho hc a
  refine hn.mono ?_
  intro q hq ht hl hr
  obtain ⟨σ,hσ,h⟩ := hq ht
  have he := (B.M.act_segre B.M hb hb σ a).symm.trans hσ
  have hl' : hb.act σ z = q.fst := congrArg (fun t : (B.product B).X => t.fst) he
  have hr' : hb.act σ x = q.snd := congrArg (fun t : (B.product B).X => t.snd) he
  change V.ConjugateOrbit hb Y y u σ (hb.act σ z) at h
  rw [hl'] at h
  obtain ⟨_,b,hb',ho'⟩ := h
  let Q := AnchorSpread.piece B (subvarietyAction (hb.act σ) Y)
  have hp : q.snd ∈ ((subvarietyAction (hb.act σ) Y) : Set B.X) := ⟨x,hx,hr'⟩
  have hu := V.exists_anchor_graph hp Q b ho'
  have hh : V.AnchorGraph (Q.val b) (Q.val b) q.snd q.snd ((V.transition (V.covers q.fst) hl).l.mulVec u) := hu
  change Q.val b = q.fst at hb'
  rw [hb'] at hh
  exact V.anchorGraph_remark hl hr hh
end Variation

end
end ZilberPink.Coordinates
