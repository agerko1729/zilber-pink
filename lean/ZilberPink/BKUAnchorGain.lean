import ZilberPink.BKUAnchorJoint
import ZilberPink.BKUAnchorCompare
import ZilberPink.BKUAnchorRank

/-!
# Taking arithmetic envelopes contracts differences of Hodge orbit dimensions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

variable (hb : B.M.StableOverAlgebraics)

/-- The increase in generic orbit dimension on passing to the
smallest closed subvariety over the algebraic numbers. -/
def envelopeGain (Y : Subvariety B.X) : ℤ := V.data.a (hb.envelope Y) - V.data.a Y

theorem envelopeGain_nonneg (Y : Subvariety B.X) : 0 ≤ V.envelopeGain hb Y :=
  sub_nonneg.mpr (V.domain_mono (hb.le_envelope Y))

/-- The comparison with a single point works on arbitrary
irreducible inputs and includes singular points. -/
theorem envelopeGain_le_point {Y : Subvariety B.X} {x : B.X} (hx : x ∈ (Y : Set B.X)) :
    V.envelopeGain hb Y ≤ V.envelopeGain hb (ZilberPink.point x) := by
  let P := AnchorSpread.piece B Y
  obtain ⟨y,hy,hr,hm⟩ := V.exists_generic_piece_mark hb P
  let z := P.val y
  let W := V.endomorphisms.endomorphisms
  have ho : (W.pullback P.regular).FiniteMonodromyOrbit y (V.gradingVector z) :=
    (V.pullback P.regular).finiteOrbit_gradingVector hm
  have h := V.point_gain_le_of_graph hb z x (W.near_joint_graph hb hx y ho)
  unfold envelopeGain
  rw [←hy,←hr,V.domain_point]
  exact h

theorem envelopeGain_minimum (Y : Subvariety B.X) :
    IsLeast ((fun x => V.envelopeGain hb (ZilberPink.point x)) '' (Y : Set B.X)) (V.envelopeGain hb Y) := by
  obtain ⟨x,hx,he,hm⟩ := V.exists_point_envelope_max hb Y
  constructor
  · exact ⟨x,hx,by simp only [envelopeGain,he,V.domain_point,hm]⟩
  rintro _ ⟨y,hy,rfl⟩
  exact V.envelopeGain_le_point hb hy

theorem envelopeGain_antitone : Antitone (V.envelopeGain hb) := by
  intro Z Y h
  exact (V.envelopeGain_minimum hb Y).2 (image_mono h (V.envelopeGain_minimum hb Z).1)

/-- Taking envelopes does not increase a loss of orbit dimension.
The analogous assertion for losses of defect would also need a
comparison of the dimensions gained by the two subvarieties. -/
theorem envelope_contraction {Z Y : Subvariety B.X} (h : Z ≤ Y) :
    V.data.a (hb.envelope Y) - V.data.a (hb.envelope Z) ≤ V.data.a Y - V.data.a Z := by
  have hh := V.envelopeGain_antitone hb h
  unfold envelopeGain at hh
  omega
end Variation

end
end ZilberPink.Coordinates
