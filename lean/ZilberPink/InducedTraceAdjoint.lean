import ZilberPink.InducedTraceTransfer
import ZilberPink.AdjointTraceCriterion
import ZilberPink.PropagationRestriction

/-!
# Exact comparison between an arithmetic covering curve and its direct image on the line
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open ZilberPink.Arithmetic DirectImage
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r q : ℕ}
    {M : ProjectiveModel X n} {P : Finset ℂ} {G : M.CurveProjection P}
    (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

theorem finiteTrace_iff_push (hs : M.Smooth) (C : Charts G.regular q) (V : Variation M r) :
    hG.FiniteTrace hx V ↔ (traceOrbit (hG.lineAction hx) (matrixTrace ((C.push V).dyadicPi (G.f x)))).Finite := by
  refine ⟨fun h => ?_,hG.finiteTrace_of_push hx hs C V⟩
  let B := hG.galoisGroup hx
  have hi : B.subtype.range.FiniteIndex := by rw [Subgroup.range_subtype]; exact hG.finiteIndex_galoisGroup hx
  refine (finite_traceOrbit_iff_pull _ _ B.subtype hi).mpr ?_
  have hk : (G.regular.loops x).range.FiniteIndex :=
    PathCover.finite_index_of_finite_fiber G.cover (M.point x) (G.finite _)
  exact C.finite_dyadic_push V x (AffineLine.smooth P) hk
    (fun b : B => AffineLine.galoisAction_apply_continuous _ _ b.val) (hG.completed_galoisAction hx) h

variable {hs : M.Smooth} {V : Variation M r} (D : V.MonodromySplit hs x) (C : Charts G.regular q)

theorem hasAdjoint_iff_push_returns : hG.HasAdjoint hx D ↔
    AffineLine.HodgeReturns hG.punctures (x := G.f x) (hG.planePoint_algebraic hx) (C.push V) :=
  (hG.hasAdjoint_iff_finiteTrace hx D).trans
    ((hG.finiteTrace_iff_push hx hs C V).trans (AffineLine.finite_traceOrbit_iff_hodgeReturns _ _ _))

theorem hasAdjoint_iff_push_moving_returns : hG.HasAdjoint hx D ↔
    AffineLine.HodgeReturns hG.punctures (x := G.f x) (hG.planePoint_algebraic hx) (C.push D.moving.variation) :=
  (hG.hasAdjoint_iff hx D).trans
    ((hG.finiteTrace_iff_push hx hs C _).trans (AffineLine.finite_traceOrbit_iff_hodgeReturns _ _ _))

theorem hasAdjoint_iff_push (D' : (C.push V).MonodromySplit (AffineLine.smooth P) (G.f x)) :
    hG.HasAdjoint hx D ↔ AffineLine.HasAdjoint hG.punctures (hG.planePoint_algebraic hx) D' :=
  (hG.hasAdjoint_iff_push_returns hx D C).trans (AffineLine.hasAdjoint_iff_original_returns _ _ _).symm

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
