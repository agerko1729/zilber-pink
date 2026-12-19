import ZilberPink.AAICompletedSheet
import ZilberPink.AAILine
import ZilberPink.AOCurve

/-!
# Trace orbit reduction to one punctured line

We require compatibility of the two maps with the
specified automorphisms only at the level of traces.
No action on the marked sheet is assumed.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.LineRestriction

open Arithmetic DirectImage

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (D : M.LineRestriction) (x : D.curve.C.X) (V : Variation M r)

noncomputable abbrev LineGroup := (AffineLine.model D.curve.P).LoopCompletion (D.curve.proj.f x)
noncomputable abbrev CurveGroup := D.curve.C.M.LoopCompletion x
noncomputable abbrev BaseGroup := M.LoopCompletion (D.curve.f x)

noncomputable abbrev toLine := D.curve.proj.regular.completed x
noncomputable abbrev toBase := D.curve.regular.completed x
noncomputable abbrev lineRep := (D.variation V).dyadicPi (D.curve.proj.f x)
noncomputable abbrev baseRep := V.dyadicPi (D.curve.f x)

theorem surjective_toBase : Function.Surjective (D.toBase x) :=
  Trace.completedMap_surjective _ (D.curve.loops_at _)

theorem separates : TraceSeparates ((D.lineRep x V).comp (D.toLine x)) := by
  unfold lineRep toLine
  rw [← Variation.dyadicPi_pullback]
  exact Variation.dyadicPi_separates _ _ D.curve.C.smooth

theorem marked (c : D.CurveGroup x) :
    insertAt (r := r) (K := ℚ_[2]) (D.charts.mark x) * D.baseRep x V (D.toBase x c) =
      D.lineRep x V (D.toLine x c) * insertAt (r := r) (K := ℚ_[2]) (D.charts.mark x) := by
  have he := D.charts.dyadic_mark (V.pullback D.curve.regular) x c
  rw [V.dyadicPi_pullback D.curve.regular x] at he
  exact he

variable {B : Type*} (α : B → MulAut (D.LineGroup x))
    (β : B → MulAut (D.CurveGroup x)) (γ : B → MulAut (D.BaseGroup x))

theorem finite_orbit
    (hl : ∀ b c, (D.lineRep x V (D.toLine x (β b c))).trace = (D.lineRep x V (α b (D.toLine x c))).trace)
    (hs : ∀ b c, (D.baseRep x V (D.toBase x (β b c))).trace = (D.baseRep x V (γ b (D.toBase x c))).trace)
    (hf : (traceOrbit α (matrixTrace (D.lineRep x V))).Finite) :
    (traceOrbit γ (matrixTrace (D.baseRep x V))).Finite := by
  let A := insertAt (r := r) (K := ℚ_[2]) (D.charts.mark x)
  refine finite_traceOrbit_of_curve α β γ _ _ (D.surjective_toBase x) _ _ hl hs (D.separates x V)
    (Matrix.toLin' A) (insertAt_injective _) ?_ hf
  intro c w
  change A.mulVec _ = Matrix.mulVec _ (A.mulVec w)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, D.marked x V c]

end ZilberPink.Coordinates.ProjectiveModel.LineRestriction
