import ZilberPink.FrozenOneSquare
import ZilberPink.MRCover

/-!
# A single square for a moving loop realization

A comparison on an actual finite cover of the source is
sufficient. Finiteness is assumed on all closed inputs of
the ordinary square of the system supplying the comparison.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function WeightedVariation
noncomputable section
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}

theorem MonodromySplit.finiteOptima_of_represented_square (D : V.MonodromySplit hs z)
    {A B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {f : A.X → X} {g : A.X → B.X}
    (hf : A.M.RegularInCharts M f) (hg : A.M.RegularInCharts B.M g) (ho : Surjective f)
    (hh : ∀ x, (f ⁻¹' {x}).Finite)
    (hr : (W.V.pullback hg).LocalHodgeRepresentation (D.moving.variation.pullback hf))
    (hW : (W.V.productSum W.V rfl).FiniteOptima) : V.FiniteOptima := by
  have hc : (D.fixed.variation.pullback hf).data.p (whole A.X) = 0 := by
    rw [D.fixed.variation.pullback_period hf hs,hf.imageClosure_whole ho.denseRange,D.zero]
  have hj : (D.joint.V.pullback hf).FiniteOptima :=
    FrozenOne.fixed_of_square W (WeightedVariation.pullback hf D.moving.weighted) (WeightedVariation.pullback hf D.fixed.weighted) hg hW hr hc
  have ht := FiniteOptima.of_finite_fibers hf hs ho hh hj
  exact ht.shift 0 (fun Y => by rw [D.orbit,add_zero])

theorem MovingLoopRealization.finiteOptima_of_square (R : V.MovingLoopRealization hs)
    (h : (R.W.V.productSum R.W.V rfl).FiniteOptima) : V.FiniteOptima :=
  R.D.finiteOptima_of_represented_square R.W R.map R.regular R.onto R.fibers R.representation h

end
end ZilberPink.Coordinates.Variation
