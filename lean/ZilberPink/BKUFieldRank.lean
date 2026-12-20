import ZilberPink.BKUFieldProjector
import ZilberPink.BKUFieldEnd
import ZilberPink.BKUFieldEndRemark
import ZilberPink.BKUFieldFailure

/-!
# Orbit dimension on the arithmetic envelope from ordinary derivatives below order r⁴
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Function Set Filter
open scoped Topology
noncomputable section

open CovariantRow
variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {hb : B.M.StableOverAlgebraics}
    {x : B.X} {L : B.M.ImmersedPlot (whole B.X) x s}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hb L)

/-- Use the center marking of the original variation, then pass
twice to endomorphisms. -/
def projectorPatch : V.endomorphisms.endomorphisms.ArithmeticPatch L :=
  D.remark.endomorphisms.endomorphisms

theorem short_projector_iff :
    D.projectorPatch.ShortSlots P (V.gradingVector x) ↔
      V.pointOrbitRank x = V.data.a (hb.envelope (ZilberPink.point x)) :=
  (D.projectorPatch.shortSlots_iff P rfl (V.gradingVector_real x)).trans
    (V.gradingVector_persists_iff (B:=B) (hb.le_envelope (ZilberPink.point x) (mem_singleton x)))

/-- The same projector works in every choice of chart. The negative
slot and derivative directions may depend on the chart. -/
theorem projector_crossing (h : V.pointOrbitRank x < V.data.a (hb.envelope (ZilberPink.point x))) :
    let F := D.projectorPatch
    ∃ (j : Fin ((r*r)*(r*r))) (l : List (Fin P.d)) (i : Fin P.d),
      V.endomorphisms.endomorphisms.label j < 0 ∧ l.length + 1 < r^4 ∧
      let b := (F.fieldEquation P).word (F.flagRow P j) l
      Equation.pair b (F.transported P (V.gradingVector x)) 0 = 0 ∧
        along i (Equation.pair b (F.transported P (V.gradingVector x))) 0 ≠ 0 := by
  have hh := D.projectorPatch.field_crossing P rfl (V.gradingVector_real x) (V.gradingVector_piece x)
    (fun ht => h.ne ((D.short_projector_iff P).mp ht))
  rw [show r^4 = (r*r)*(r*r) by ring]
  exact hh

theorem projector_linearFailure (h : V.pointOrbitRank x < V.data.a (hb.envelope (ZilberPink.point x))) :
    D.projectorPatch.LinearFailure P (V.gradingVector x) :=
  D.projectorPatch.linearFailure_of_not_short P rfl (V.gradingVector_real x) (V.gradingVector_piece x)
    (fun ht => h.ne ((D.short_projector_iff P).mp ht))

/-- A first-order test involving only arithmetic relations linear
in a single transported flat tensor suffices. -/
theorem rank_eq_of_linear (h : ¬ D.projectorPatch.LinearFailure P (V.gradingVector x)) :
    V.pointOrbitRank x = V.data.a (hb.envelope (ZilberPink.point x)) := by
  have hx := hb.le_envelope (ZilberPink.point x) (mem_singleton x)
  exact le_antisymm ((V.domain_isGreatest _).2 ⟨x,hx,rfl⟩)
    (le_of_not_gt fun ht => h (D.projector_linearFailure P ht))

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
