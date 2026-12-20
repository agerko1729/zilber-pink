import ZilberPink.BKUAnchorGain
import ZilberPink.BKUFieldOptimum
import ZilberPink.BKUFieldAllowance

/-!
# A uniform lower bound for the orbit gain everywhere on a nonarithmetic optimum
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

variable (hb : B.M.StableOverAlgebraics) {A : Set B.X} {Z : Subvariety B.X}
    (hA : Chow.DefinedOverAlgebraics B.M.chow A) (hZ : Z ∈ optima V.data.e (inside A))
    (hn : ¬ Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) {x : B.X} (hx : x ∈ (Z : Set B.X))

include hA hZ hn hx in
theorem optimum_point_gain :
    1 ≤ sdim (hb.envelope Z) - sdim Z ∧
      sdim (hb.envelope Z) - sdim Z < V.envelopeGain hb (ZilberPink.point x) := by
  obtain ⟨hl,he⟩ := V.optimum_envelope_gap hb hA hZ hn
  have ht := V.envelopeGain_le_point hb hx
  unfold envelopeGain at ht ⊢
  omega

include hA hZ hn hx in
theorem optimum_all_projector_failure {s : ℕ} {L : B.M.ImmersedPlot (whole B.X) x s}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hb L) :
    ¬ D.projectorPatch.ShortSlots P (V.gradingVector x) ∧
      D.projectorPatch.LinearFailure P (V.gradingVector x) := by
  obtain ⟨hl,ht⟩ := V.optimum_point_gain hb hA hZ hn hx
  rw [envelopeGain,V.domain_point] at ht
  have hh : V.pointOrbitRank x < V.data.a (hb.envelope (ZilberPink.point x)) := by omega
  exact ⟨fun h => hh.ne ((D.short_projector_iff P).mp h),D.projector_linearFailure P hh⟩

include hA hZ hx in
/-- Comparison at just one point suffices. The error may be as large
as the dimension gained by the entire optimum. -/
theorem optimum_defined_of_lift
    (h : FieldProjector.LiftLinear hb V x (sdim (hb.envelope Z) - sdim Z)) :
    Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  by_contra hn
  have ht := (V.optimum_point_gain hb hA hZ hn hx).2
  rw [envelopeGain,V.domain_point] at ht
  have hm := h.bound
  omega
end Variation

end
end ZilberPink.Coordinates
