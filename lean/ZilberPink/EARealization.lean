import ZilberPink.EACover
import ZilberPink.FFArithmetic

/-!
# Realizing just the moving variation

On a cover the moving part is a local quotient of a list of
pullbacks from a single stable model. No arithmetic model
is required for the fixed variation or the cover.
-/

namespace ZilberPink.Coordinates

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {w : ℤ}

namespace WeightedVariation

/-- Geometric hypotheses only. Arithmetic estimates for W
on powers are stated separately. -/
structure MovingRealization (V : WeightedVariation M w) where
  C : ModelObj
  f : C.X → X
  map : C.M.RegularInCharts M f
  onto : Function.Surjective f
  fibers : ∀ x, (f ⁻¹' {x}).Finite
  B : ModelObj
  stable : B.M.StableOverAlgebraics
  W : WeightedVariation B.M w
  slots : List (WeightedVariation C.M w)
  maps : ∀ U ∈ slots, ∃ (g : C.X → B.X) (hg : C.M.RegularInCharts B.M g), pullback hg W = U
  quotient : (sum slots).V.LocalHodgeQuotient (V.V.pullback map)

namespace MovingRealization

variable {V : WeightedVariation M w}

theorem finiteOptima_plus (R : V.MovingRealization) (hs : M.Smooth) (h : R.B.ArithmeticJointFinite R.W)
    (F : WeightedVariation M w) (hp : F.V.data.p (whole X) = 0) : (V.plus F).V.FiniteOptima := by
  have he : R.map.imageClosure (whole R.C.X) = whole X := by
    apply SetLike.coe_injective
    change closure (R.f '' univ) = univ
    rw [image_univ, R.onto.range_eq, closure_univ]
  have hc : (F.V.pullback R.map).data.p (whole R.C.X) = 0 := by
    rw [F.V.pullback_period R.map hs, he, hp]
  apply Variation.FiniteOptima.of_finite_fibers R.map hs R.onto R.fibers
  exact R.C.finiteOptima_plus_of_pullbacks R.B R.W (pullback R.map V) (pullback R.map F)
    R.slots R.maps R.quotient hc R.stable h

end MovingRealization
end WeightedVariation
end ZilberPink.Coordinates
