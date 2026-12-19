import ZilberPink.MRMoving
import ZilberPink.MVPullback

/-!
# A realization on a finite cover from a loop comparison

The assumption supplies a polarized variation on the total
space. To recognize the pullback of the moving adjoint it
suffices to compare the underlying loop matrices.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m r t : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {V : Variation M r} {hs : M.Smooth} {f : T → X} {hf : N.RegularInCharts M f} {z : T}
    (D : V.MonodromySplit hs (f z))

theorem MonodromySplit.pullback_representation_of_loopMap (ht : N.Smooth)
    (hc : IsCoveringMap hf.onPoints) (hh : ∀ x, (f ⁻¹' {x}).Finite)
    {U : Variation N t} (hw : U.weight = 0) {F : Mat t →ₗ[ℂ] Mat D.s}
    (h : U.LoopMap (D.moving.variation.pullback hf) z F) :
    U.LocalHodgeRepresentation (D.moving.variation.pullback hf) := by
  let W := D.moving.variation
  obtain ⟨B⟩ := W.exists_monodromySplit_smooth hs (f z)
  obtain ⟨B'⟩ := (W.pullback hf).exists_monodromySplit_smooth ht z
  exact (h.moving_representation hw B').trans
    ((B.moving_pullback_representations B' hc hh).1.trans ((D.moving_representation B).pullback hf))

/-- A stable base with a weight-zero variation whose pullback
has the indicated comparison on every loop. Neither a Hodge
intertwiner nor an arithmetic field for the embedding is assumed. -/
structure MovingLoopRealization (V : Variation M r) (hs : M.Smooth) where
  C : ModelObj
  f : C.X → X
  map : C.M.RegularInCharts M f
  covering : IsCoveringMap map.onPoints
  onto : Function.Surjective f
  fibers : ∀ x, (f ⁻¹' {x}).Finite
  z : C.X
  D : V.MonodromySplit hs (f z)
  B : ModelObj
  stable : B.M.StableOverAlgebraics
  W : WeightedVariation B.M 0
  j : C.X → B.X
  regular : C.M.RegularInCharts B.M j
  compare : Mat W.r →ₗ[ℂ] Mat D.s
  loops : (W.V.pullback regular).LoopMap (D.moving.variation.pullback map) z compare

namespace MovingLoopRealization

variable (R : V.MovingLoopRealization hs)

theorem representation :
    (R.W.V.pullback R.regular).LocalHodgeRepresentation (R.D.moving.variation.pullback R.map) :=
  R.D.pullback_representation_of_loopMap R.C.smooth R.covering R.fibers R.W.weight R.loops

noncomputable def represented : R.D.moving.weighted.RepresentedOnCover where
  C := R.C
  f := R.f
  map := R.map
  onto := R.onto
  fibers := R.fibers
  B := R.B
  stable := R.stable
  ambientWeight := 0
  W := R.W
  slots := [WeightedVariation.pullback R.regular R.W]
  maps _ hu := ⟨R.j, R.regular, (List.mem_singleton.mp hu).symm⟩
  representation := by
    rw [WeightedVariation.sum_singleton]
    exact R.representation

theorem finiteOptima (h : R.B.ArithmeticJointFinite R.W) : V.FiniteOptima :=
  R.D.finite_of_representation R.represented h

end MovingLoopRealization
end ZilberPink.Coordinates.Variation
