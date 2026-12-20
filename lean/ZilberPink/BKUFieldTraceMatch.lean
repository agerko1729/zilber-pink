import ZilberPink.BKUFieldTrace
import ZilberPink.BKUFieldNormalize
import ZilberPink.BKUFieldRelationBound

/-!
# A test for exact return of a rational Lie projector
-/

namespace ZilberPink.Coordinates.FieldProjector

open Function Set Filter
open scoped Topology
noncomputable section

open EndHodge GradingProjector
variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {x : B.X}

variable {hb : B.M.StableOverAlgebraics} {L : B.M.ImmersedPlot (whole B.X) x s}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hb L)

/-- Membership in the generated field is stronger than algebraicity
over it. Trace supplies the normalization for a nonzero projector. -/
theorem allConjugatesMatch_iff (T : Candidate (B:=B) V x) :
    D.projectorPatch.AllConjugatesMatch P T.u ↔
      (∀ i, D.projectorPatch.transported P T.u 0 i ∈ FieldRelation.baseField (P.C.g 0)) ∧
        D.projectorPatch.HasLeibnizLifts P T.u := by
  rw [D.projectorPatch.leibnizLifts_iff_not_linearFailure]
  exact D.projectorPatch.allConjugatesMatch_iff_of_normalized P (T.trace_normalization D P)

/-- No search over automorphisms or scalars is needed when the
projector in de Rham coordinates belongs to the generated field. -/
theorem firstOrderMatch_iff_of_mem (T : Candidate (B:=B) V x)
    (h : ∀ i, D.projectorPatch.transported P T.u 0 i ∈ FieldRelation.baseField (P.C.g 0)) :
    D.projectorPatch.FirstOrderMatch P T.u ↔ D.projectorPatch.AllConjugatesMatch P T.u :=
  ⟨fun hm => (D.projectorPatch.allConjugatesMatch_iff_of_normalized P
    (T.trace_normalization D P)).mpr ⟨h,hm.not_failure⟩,fun hm => hm.firstOrderMatch⟩
end
end ZilberPink.Coordinates.FieldProjector
