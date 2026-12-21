import ZilberPink.BKUBalanceFinite
import ZilberPink.SpinProductList
import ZilberPink.MatchSpinSmall

/-!
# Removing the orbit dimension of full ternary factors

The sublist can include every full ternary factor. There is no
arithmetic or smoothness condition on the irreducible input
in the residual bound.
-/

namespace ZilberPink.Coordinates.PairProjector

open Set WeightedVariation IrreducibleFactors AffinePrincipal
noncomputable section
variable {d : ℕ} {w : ℤ} {p : PrimeChart.Pol d} (hp : p ≠ 0)
    (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (L K : List (WeightedVariation (obj p hp).M w)) (hK : K.Sublist L)
    (ht : ∀ T ∈ K, SpinProduct.FullTernary (A := obj p hp) T.V)
    (Y : Subvariety (obj p hp).X)

include hK ht in
theorem residual_support_ternary :
    (sum L).V.residualDrops (B := obj p hp) (stable p ha hp) Y ⊆
      (sum L).V.relativeSupport (B := obj p hp) (sum K).V (stable p ha hp) Y :=
  (quotient_of_sublist hK).representation.residual_subset_relativeSupport
    (B := obj p hp) (stable p ha hp) (SpinProduct.principal_list hp ha K ht) Y

include hK ht in
theorem bound_pointEnvelope_ternary {x : (obj p hp).X}
    (hx : x ∈ PointExcess.drops False (sum L).V Y (cutoff (B := obj p hp) (stable p ha hp) Y))
    (ho : x ∉ (sum L).V.relativeSupport (B := obj p hp) (sum K).V (stable p ha hp) Y) :
    Bound (B := obj p hp) L Y ((Y : Set (obj p hp).X) ∩
      ((stable p ha hp).envelope (point x) : Set (obj p hp).X)) :=
  bound_pointEnvelope_off_support (B := obj p hp) (stable p ha hp) L (quotient_of_sublist hK).representation
    (SpinProduct.principal_list hp ha K ht) Y hx ho

variable (hr : (sum L).V.data.a Y ≤ (sum K).V.data.a Y +
  max 1 (sdim ((stable p ha hp).envelope Y) - (sum K).V.data.p ((stable p ha hp).envelope Y)))

include hK ht hr in
theorem residual_empty_ternary :
    (sum L).V.residualDrops (B := obj p hp) (stable p ha hp) Y = ∅ :=
  (quotient_of_sublist hK).representation.residual_empty_of_period_gap (B := obj p hp) (stable p ha hp)
    (SpinProduct.principal_list hp ha K ht) (by unfold Variation.relativeOrbitRank; omega)

include hK ht hr in
theorem residual_bound_ternary :
    Bound (B := obj p hp) L Y ((sum L).V.residualDrops (B := obj p hp) (stable p ha hp) Y) := by
  rw [residual_empty_ternary hp ha L K hK ht Y hr]
  exact ⟨0, fun _ hx => hx.elim⟩

include ha hK ht in
theorem optima_eq_ternary (hr : (sum L).V.data.a Y ≤ (sum K).V.data.a Y + 1)
    (hy : Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set (obj p hp).X)) :
    optima (sum L).V.data.e (inside (Y : Set (obj p hp).X)) =
      optima (sum L).V.data.e ((obj p hp).M.arithmeticInside (Y : Set (obj p hp).X)) :=
  (quotient_of_sublist hK).representation.optima_eq_of_relative_one (B := obj p hp) (stable p ha hp)
    (SpinProduct.principal_list hp ha K ht) hy (by unfold Variation.relativeOrbitRank; omega)

open Fuchsian.SpinSquare.Dimension
variable {r : ℕ} {U : Variation (obj p hp).M r} {z : (obj p hp).X}
    {D : U.MonodromySplit (obj p hp).smooth z}

/-- In the split case with at most two represented orbit
dimensions, one bound covers all large losses outside the
arithmetic rank equalities below. -/
theorem bound_split_ternary_one
    (h : (sum L).V.LocalHodgeRepresentation U) (hD : TernaryIdeals (A := obj p hp) D)
    (hf : U.FullMonodromyLie (obj p hp).smooth z) (hn : NullIdeals (A := obj p hp) D)
    (hd : U.data.a (whole (obj p hp).X) ≤ 2) (he : (sum L).V.data.a Y ≤ U.data.a Y + 1) :
    Bound (B := obj p hp) L Y
      {x ∈ PointExcess.drops False (sum L).V Y (cutoff (B := obj p hp) (stable p ha hp) Y) |
        ¬ (Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set (obj p hp).X) ∧
          Chow.DefinedOverAlgebraics (obj p hp).M.chow {x} ∧ U.data.p Y = sdim Y ∧
          (sum L).V.data.a Y = (sum L).V.pointOrbitRank x + sdim Y + 1 ∧
          (sum L).V.relativeOrbitRank (B := obj p hp) U Y = 1 ∧
          (sum L).V.relativeOrbitRank (B := obj p hp) U (point x) = 0)} :=
  bound_of_represented_one (B := obj p hp) (stable p ha hp) L h Y
    (hD.arithmetic_specials ha hf) (hD.finite_le_two hn hd) (by unfold Variation.relativeOrbitRank; omega)

end
end ZilberPink.Coordinates.PairProjector
