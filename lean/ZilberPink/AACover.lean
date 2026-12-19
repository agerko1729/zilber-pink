import ZilberPink.EAAdjoint
import ZilberPink.EARealization
import ZilberPink.FFCombined

/-!
# Separating moving and fixed subvariations on a cover

The splitting may exist only after a surjective regular map with
finite fibers. In a common reference marking upstairs, the sum
of the two spaces must contain the brackets with the grading.
Containing the generic commutator span suffices by
`capturesBrackets_of_derived`. The period-zero summand need not
be maximal. Neither summand needs to descend to the original base.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

/-- Geometric data on a smooth irreducible cover. The subspaces
are disjoint over ℂ. No joint lattice saturation is required. -/
structure AdjointCover where
  C : ModelObj
  f : C.X → X
  map : C.M.RegularInCharts M f
  onto : Function.Surjective f
  fibers : ∀ x, (f ⁻¹' {x}).Finite
  z : C.X
  s : ℕ
  t : ℕ
  E : IntegralEmbedding (r * r) s
  F : IntegralEmbedding (r * r) t
  moving : ((V.pullback map).based C.smooth z).endomorphisms.Subsystem E
  fixed : ((V.pullback map).based C.smooth z).endomorphisms.Subsystem F
  disjoint : Disjoint E.space F.space
  captures : ((V.pullback map).based C.smooth z).CapturesBrackets (E.space ⊔ F.space)
  zero : fixed.variation.data.p (whole C.X) = 0

namespace AdjointCover

variable {V} (D : V.AdjointCover) (hs : M.Smooth)
include hs

theorem finite_of_joint (h : (D.moving.weighted.plus D.fixed.weighted).V.FiniteOptima) :
    V.FiniteOptima := by
  have ha := ((V.pullback D.map).based D.C.smooth D.z).finiteOptima_of_subsystems
    D.moving D.fixed D.disjoint D.captures h
  apply FiniteOptima.of_finite_fibers D.map hs D.onto D.fibers
  simpa only [FiniteOptima, based_data] using ha

/-- The cover and the pullback maps may be defined over ℂ.
Only the model carrying the ambient variation must be stable. -/
theorem finite_of_pullbacks (B : ModelObj) (W : WeightedVariation B.M 0)
    (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation D.C.M 0))
    (hl : ∀ U ∈ L, ∃ (g : D.C.X → B.X) (hg : D.C.M.RegularInCharts B.M g),
      WeightedVariation.pullback hg W = U)
    (hq : (WeightedVariation.sum L).V.LocalHodgeQuotient D.moving.variation)
    (h : B.ArithmeticJointFinite W) : V.FiniteOptima :=
  D.finite_of_joint hs (D.C.finiteOptima_plus_of_pullbacks B W D.moving.weighted
    D.fixed.weighted L hl hq D.zero hb h)

/-- A further cover for the realization of the moving part
may be chosen after the two subsystems have been separated. -/
theorem finite_of_realization (R : D.moving.weighted.MovingRealization)
    (h : R.B.ArithmeticJointFinite R.W) : V.FiniteOptima :=
  D.finite_of_joint hs (R.finiteOptima_plus D.C.smooth h D.fixed.weighted D.zero)

end AdjointCover
end ZilberPink.Coordinates.Variation
