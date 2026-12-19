import ZilberPink.AAIVariation
import ZilberPink.AAILift
import ZilberPink.AAGCurveTransport
import ZilberPink.AAGCurveProjection

/-!
# From a smooth model to one punctured line

The curve, the projection and the degree of the direct
image are chosen independently of the variation.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} (G : M.CurveProjection P)

theorem CurveProjection.exists_charts :
    ∃ q, Nonempty (DirectImage.Charts G.regular q) := by
  letI := (AffineLine.model P).pathConnected_points
  let y : (AffineLine.model P).Points := Classical.arbitrary _
  obtain ⟨q,⟨T⟩⟩ := DirectImage.exists_sheets G.cover y (G.finite y)
  exact ⟨q,⟨⟨G.cover,T,fun hc hf => G.plot_of_lift hc hf⟩⟩⟩

structure LineRestriction (M : ProjectiveModel X n) where
  curve : M.SurjectiveCurve
  q : ℕ
  charts : DirectImage.Charts curve.proj.regular q

theorem exists_lineRestriction [IrreducibleSpace X] (M : ProjectiveModel X n) (hs : M.Smooth) :
    Nonempty M.LineRestriction := by
  obtain ⟨A⟩ := M.exists_surjective_curve hs
  obtain ⟨q,⟨C⟩⟩ := A.proj.exists_charts
  exact ⟨⟨A,q,C⟩⟩

namespace LineRestriction

variable (D : M.LineRestriction) (V : Variation M r)

theorem degree_pos : 0 < D.q :=
  Nat.zero_lt_of_lt (D.charts.mark (D.curve.C.M.value D.curve.w)).isLt

noncomputable def variation : Variation (AffineLine.model D.curve.P) (D.q*r) :=
  D.charts.push (V.pullback D.curve.regular)

@[simp] theorem weight : (D.variation V).weight = V.weight := rfl

end LineRestriction
end ZilberPink.Coordinates.ProjectiveModel
