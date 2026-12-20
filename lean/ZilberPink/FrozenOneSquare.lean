import ZilberPink.FrozenOneOptima
import ZilberPink.ABAProduct
import ZilberPink.PullbackZilberPink

/-!
# The ordinary square suffices for removing a fixed part

The square is tested on all closed inputs. A regular
pullback and a local Hodge representation may precede
the addition of any period-zero summand.
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set WeightedVariation
noncomputable section
variable {B A : ModelObj} {w v : ℤ} (W : WeightedVariation B.M w) (U C : WeightedVariation A.M v)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

theorem pair_of_square (h : (W.V.productSum W.V rfl).FiniteOptima)
    (hu : (W.V.pullback hf).LocalHodgeRepresentation U.V) (x : A.X) : (U.V.frozenPair x).FiniteOptima := by
  let F := hf.segreMk (A.M.regular_const B.M (f x))
  let V := pullback hf W
  have ht : (pair V x).V.FiniteOptima := h.regular_pullback F (B.product B).smooth
  have hh : (pair V x).V.LocalHodgeRepresentation (pair U x).V :=
    representation_plus (representation_freeze (U:=V) (U':=U) hu x) hu
  exact hh.finiteOptima A.smooth ht

theorem fixed_of_square (h : (W.V.productSum W.V rfl).FiniteOptima)
    (hu : (W.V.pullback hf).LocalHodgeRepresentation U.V) (hc : C.V.data.p (whole A.X) = 0) :
    (U.plus C).V.FiniteOptima :=
  finiteOptima U C hc (pair_of_square W U hf h hu)

theorem split_of_square {z : A.X} (D : U.V.MonodromySplit A.smooth z)
    (h : (W.V.productSum W.V rfl).FiniteOptima)
    (hu : (W.V.pullback hf).LocalHodgeRepresentation D.moving.variation) : U.V.FiniteOptima :=
  moving_finiteOptima U D (pair_of_square W D.moving.weighted hf h hu)

theorem moving_square {z : B.X} (D : W.V.MonodromySplit B.smooth z)
    (h : (D.moving.variation.productSum D.moving.variation rfl).FiniteOptima) : W.V.FiniteOptima :=
  split_of_square D.moving.weighted W B.M.regular_id D h (.refl _)

theorem zilberPink_of_moving_square {z : B.X} (D : W.V.MonodromySplit B.smooth z)
    (h : (D.moving.variation.productSum D.moving.variation rfl).FiniteOptima) :
    Variation.PullbackZilberPink (A:=B) W.V :=
  W.V.pullbackZilberPink_iff.mpr (moving_square W D h)

end
end ZilberPink.Coordinates.FrozenOne
