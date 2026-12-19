import ZilberPink.PeriodFactorCurve
import ZilberPink.PeriodFactorAdjoint
import ZilberPink.MOSplit

/-!
# Integral flat comparison on the finite covering

On the variation itself it suffices that the monodromy
at the reference point be torsion-free. For the generic
adjoint and its subsystems there is no such condition.
-/

namespace ZilberPink.Coordinates.Variation.PeriodCurveFactor

open EndHodge

variable {A : ModelObj} {r s : ℕ} {V : Variation A.M r} {z : A.X} {C : A.M.SurjectiveCurve}
    (D : V.PeriodCurveFactor z C)

/-- Both systems here are pullbacks of W. The comparison
is unique with the prescribed transport at the reference point. -/
def FlatComparison (W : Variation A.M s) : Prop :=
  ∃! F : D.projection.sourcePiece.B.X → RationalChange s, F D.t = W.transportChange D.path ∧
    (W.pullback D.projection.regular_left).FlatIdentification ((W.pullback C.regular).pullback D.projection.regular_right) F ∧
    ∀ u, let x := D.projection.left u
         let y := C.f (D.projection.right u)
         F u ∈ integralFlagTransports W.label (W.Q x) (W.Q y) (W.H x x) (W.H y y)

theorem flat_of_torsionFree
    (h : ∀ e ∈ V.monodromyGroup (D.projection.left D.t), IsOfFinOrder e → e = 1) :
    D.FlatComparison V := by
  apply V.flat_of_comparisonPaths D.projection.regular_left (C.regular.comp D.projection.regular_right)
    D.path D.identification V (fun _ _ _ hh => hh)
  intro γ hγ
  let x := D.projection.left D.t
  let Q : polarizedFrames V.weight V.label (V.Q x) := ⟨V.H x x,(V.polarized x x (V.covers x)).mem_polarizedFrames⟩
  exact h _ ⟨γ,rfl⟩ (PolarizedQuotient.isOfFinOrder_of_stabilizes (V.monodromyGroup x)
    (fun _ ⟨δ,hδ⟩ => hδ ▸ V.transportChange_isometry δ)
    (fun _ ⟨δ,hδ⟩ => hδ ▸ V.transportChange_integral δ) Q ⟨γ,rfl⟩ hγ)

theorem flat_adjoint {u : A.X} {E : IntegralEmbedding (r*r) s}
    (B : (V.based A.smooth u).endomorphisms.Subsystem E)
    (hE : E.space ≤ lieSubspace (V.rational_genericGroup A.smooth u)) :
    D.FlatComparison B.variation := by
  exact V.flat_of_comparisonPaths D.projection.regular_left (C.regular.comp D.projection.regular_right)
    D.path D.identification B.variation (fun _ _ _ h => (h.based A.smooth u).endomorphisms.subsystem B)
    (fun _ h => h.adjoint_loop A.smooth u D.maximal B hE)

theorem flat_moving {u : A.X} (B : V.MonodromySplit A.smooth u) :
    D.FlatComparison B.moving.variation :=
  D.flat_adjoint B.moving (le_sup_left.trans B.full.le)

theorem flat_fixed {u : A.X} (B : V.MonodromySplit A.smooth u) :
    D.FlatComparison B.fixed.variation :=
  D.flat_adjoint B.fixed (le_sup_right.trans B.full.le)

end ZilberPink.Coordinates.Variation.PeriodCurveFactor
