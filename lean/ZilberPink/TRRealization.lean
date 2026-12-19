import ZilberPink.TRArithmetic
import ZilberPink.EAConclusion

/-!
# Representing the moving variation on a cover

A joint variation pulled back from a stable model acts
through a local representation on the moving variation.
The ambient weight is arbitrary. The cover, its regular
maps and the period-zero variation need no field of
definition. Arithmetic finiteness on ambient powers is
a separate hypothesis.
-/

namespace ZilberPink.Coordinates

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {w : ℤ}

namespace WeightedVariation

structure RepresentedOnCover (V : WeightedVariation M w) where
  C : ModelObj
  f : C.X → X
  map : C.M.RegularInCharts M f
  onto : Function.Surjective f
  fibers : ∀ x, (f ⁻¹' {x}).Finite
  B : ModelObj
  stable : B.M.StableOverAlgebraics
  ambientWeight : ℤ
  W : WeightedVariation B.M ambientWeight
  slots : List (WeightedVariation C.M ambientWeight)
  maps : ∀ U ∈ slots, ∃ (g : C.X → B.X) (hg : C.M.RegularInCharts B.M g), pullback hg W = U
  representation : (sum slots).V.LocalHodgeRepresentation (V.V.pullback map)

variable {V : WeightedVariation M w}

def MovingRealization.represented (R : V.MovingRealization) : V.RepresentedOnCover :=
  ⟨R.C, R.f, R.map, R.onto, R.fibers, R.B, R.stable, w, R.W, R.slots, R.maps, R.quotient.representation⟩

theorem RepresentedOnCover.finiteOptima_plus (R : V.RepresentedOnCover) (hs : M.Smooth)
    (h : R.B.ArithmeticJointFinite R.W) (F : WeightedVariation M w) (hp : F.V.data.p (whole X) = 0) :
    (V.plus F).V.FiniteOptima := by
  have he : R.map.imageClosure (whole R.C.X) = whole X := by
    apply SetLike.coe_injective
    change closure (R.f '' univ) = univ
    rw [image_univ, R.onto.range_eq, closure_univ]
  have hc : (F.V.pullback R.map).data.p (whole R.C.X) = 0 := by
    rw [F.V.pullback_period R.map hs, he, hp]
  apply Variation.FiniteOptima.of_finite_fibers R.map hs R.onto R.fibers
  exact R.C.finiteOptima_plus_of_representation_pullbacks R.B R.W (pullback R.map V) (pullback R.map F)
    R.slots R.maps R.representation hc R.stable h

end WeightedVariation

namespace Variation

variable {r : ℕ} {V : Variation M r} {hs : M.Smooth} {x : X}

theorem AdjointCover.finite_of_representation (D : V.AdjointCover) (hs : M.Smooth)
    (R : D.moving.weighted.RepresentedOnCover) (h : R.B.ArithmeticJointFinite R.W) : V.FiniteOptima :=
  D.finite_of_joint hs (R.finiteOptima_plus D.C.smooth h D.fixed.weighted D.zero)

namespace DerivedSplit

variable (D : V.DerivedSplit hs x)

theorem finite_of_representation (R : D.moving.weighted.RepresentedOnCover) (h : R.B.ArithmeticJointFinite R.W) :
    V.FiniteOptima :=
  D.finiteOptima_iff.mp (R.finiteOptima_plus hs h D.fixed.weighted D.zero)

def RepresentedMoving : Prop :=
  4 ≤ D.s → 0 < D.moving.variation.data.p (whole X) → 2 ≤ D.moving.variation.data.a (whole X) →
    ∃ R : D.moving.weighted.RepresentedOnCover, R.B.ArithmeticJointFinite R.W

theorem finiteOptima_of_represented (h : D.RepresentedMoving) : V.FiniteOptima := by
  by_cases ha : 4 ≤ D.s ∧ 0 < D.moving.variation.data.p (whole X) ∧ 2 ≤ D.moving.variation.data.a (whole X)
  · obtain ⟨R, hf⟩ := h ha.1 ha.2.1 ha.2.2
    exact D.finite_of_representation R hf
  exact D.finiteOptima (fun hr hp hd => (ha ⟨hr, hp, hd⟩).elim)

end DerivedSplit
end Variation
end ZilberPink.Coordinates
