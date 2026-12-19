import ZilberPink.ASBetti

/-!
# Finiteness from arithmetic powers of the Betti square

When the base model is stable over the algebraic numbers,
the square is stable as well. This implication leaves
the arithmetic estimate on powers as a hypothesis.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set

variable (C : ModelObj) {r : ℕ} {V : Variation C.M r} {z : C.X}
    (D : V.MonodromySplit C.smooth z) (B : D.moving.variation.SquareSpan z C.smooth)

noncomputable def squareRealization (hs : C.M.StableOverAlgebraics) : D.moving.weighted.RepresentedOnCover where
  C := C
  f := id
  map := C.M.regular_id
  onto := Function.surjective_id
  fibers x := Set.finite_singleton x
  B := C.product C
  stable := C.M.stableOverAlgebraics_segre C.M hs hs
  ambientWeight := 0
  W := B.sub.weighted
  slots := [WeightedVariation.pullback C.M.regular_diagonal B.sub.weighted]
  maps _ hu := ⟨_, C.M.regular_diagonal, (List.mem_singleton.mp hu).symm⟩
  representation := by
    rw [WeightedVariation.sum_singleton]
    exact (D.square_subobject B).quotient.representation

theorem finiteOptima_of_betti_square (hs : C.M.StableOverAlgebraics)
    (ha : (C.product C).ArithmeticJointFinite B.sub.weighted) : V.FiniteOptima :=
  D.finite_of_representation (C.squareRealization D B hs) ha

end ZilberPink.Coordinates.ModelObj
