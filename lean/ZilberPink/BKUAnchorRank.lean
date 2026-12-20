import ZilberPink.BKUAnchorPersistence
import ZilberPink.BKUAnchorNeutral
import ZilberPink.BKUAnchorMark
import ZilberPink.BKUFieldDescent

/-!
# Preservation of orbit dimension from one point of a subvariety
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

variable (hb : B.M.StableOverAlgebraics) {Y : Subvariety B.X} {x : B.X}

/-- On a smooth stable base, the variation needs no arithmetic
connection. A single point retaining its orbit dimension on its
arithmetic envelope suffices, even if singular on Y. -/
theorem domain_envelope_of_point (hx : x ∈ (Y : Set B.X))
    (he : V.pointOrbitRank x = V.data.a (hb.envelope (ZilberPink.point x))) :
    V.data.a (hb.envelope Y) = V.data.a Y := by
  let P := AnchorSpread.piece B Y
  obtain ⟨y,hy,hr,hm⟩ := V.exists_generic_piece_mark hb P
  let z := P.val y
  let W := V.endomorphisms.endomorphisms
  have ho : (W.pullback P.regular).FiniteMonodromyOrbit y (V.gradingVector z) :=
    (V.pullback P.regular).finiteOrbit_gradingVector hm
  have hg := W.near_piece_envelope_of_point hb hx (V.near_projector_neutral hb he) y
    (V.gradingVector_rational z) ho (V.gradingVector_piece z)
  have ha := (V.gradingVector_persists_iff (B:=B)
    (hb.le_envelope (ZilberPink.point z) (mem_singleton z))).mp hg
  rw [←hy,←hr]
  exact ha.symm

theorem domain_envelope_of_algebraic_point (hx : x ∈ (Y : Set B.X))
    (ha : Chow.DefinedOverAlgebraics B.M.chow {x}) : V.data.a (hb.envelope Y) = V.data.a Y := by
  apply V.domain_envelope_of_point hb hx
  rw [(hb.envelope_eq_iff (ZilberPink.point x)).mpr ha,V.domain_point]

/-- The converse uses a very general point on Y. -/
theorem domain_envelope_iff_point :
    V.data.a (hb.envelope Y) = V.data.a Y ↔ ∃ x ∈ (Y : Set B.X),
      V.pointOrbitRank x = V.data.a (hb.envelope (ZilberPink.point x)) := by
  constructor
  · intro h
    obtain ⟨x,hx,he,hm⟩ := V.exists_point_envelope_max hb Y
    exact ⟨x,hx,by rw [he,h,hm]⟩
  rintro ⟨x,hx,he⟩
  exact V.domain_envelope_of_point hb hx he

theorem domain_envelope_of_le {Z : Subvariety B.X} (hZY : Z ≤ Y)
    (he : V.data.a (hb.envelope Z) = V.data.a Z) : V.data.a (hb.envelope Y) = V.data.a Y := by
  obtain ⟨x,hx,ht⟩ := (V.domain_envelope_iff_point hb).mp he
  exact V.domain_envelope_of_point hb (hZY hx) ht
end Variation

end
end ZilberPink.Coordinates
