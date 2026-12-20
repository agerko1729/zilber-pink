import ZilberPink.SpinSweepSlices
import ZilberPink.SpinFieldPair

/-!
# Arithmetic special subvarieties for small factors on principal opens

A period-zero factor of arbitrary size is allowed for the
moving part of the target and for full weight-zero targets.
-/

namespace ZilberPink.Coordinates.SpinSweep

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}

open AffinePrincipal

theorem line {P : Finset ℂ} (hP : ∀ t ∈ P, IsAlgebraic ℚ t) : TernaryPairs (ClosedFamily.plane P) := by
  rintro ⟨r,V,hw⟩ ⟨s,W,hu⟩ ⟨hr,hv⟩ ⟨hs,hv'⟩
  change r = 3 at hr
  change s = 3 at hs
  subst r
  subst s
  exact Fuchsian.SpinSquare.PointField.specials_pair hP hw hu hv hv'

variable {d : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)
include ha

theorem principal : TernaryPairs (obj p hp) := principal_of_lines hp ha fun _ hP => line hP

variable (L : List (WeightedVariation (obj p hp).M w))
    {r : ℕ} {T : Variation (obj p hp).M r} {z : (obj p hp).X}

theorem principal_specials (h : ∀ U ∈ L, U.r ≤ 3 ∧ 0 < U.V.data.p (whole (obj p hp).X)) :
    (sum L).V.ArithmeticSpecials :=
  (principal hp ha).list_specials (stable p ha hp) L h

theorem principal_represented_specials (h : ∀ U ∈ L, U.r ≤ 3 ∧ 0 < U.V.data.p (whole (obj p hp).X))
    (hq : (sum L).V.LocalHodgeRepresentation T) : T.ArithmeticSpecials :=
  (principal_specials hp ha L h).representation hq

variable (h : ∀ U ∈ L, 0 < U.V.data.p (whole (obj p hp).X) → U.r ≤ 3)
    (hq : (sum L).V.LocalHodgeRepresentation T)
include h hq

theorem principal_moving_specials (D : T.MonodromySplit (obj p hp).smooth z) : D.moving.variation.ArithmeticSpecials :=
  (principal hp ha).moving_specials (stable p ha hp) L (fun U hu => smallMoving_of_rank U (h U hu)) hq D

theorem principal_full_specials (hw : T.weight = 0) (ht : T.FullMonodromyLie (obj p hp).smooth z) : T.ArithmeticSpecials :=
  (principal hp ha).full_specials (stable p ha hp) L (fun U hu => smallMoving_of_rank U (h U hu)) hq hw ht

theorem principal_full_excess (hw : T.weight = 0) (ht : T.FullMonodromyLie (obj p hp).smooth z) (x : (obj p hp).X) :
    OwnEnvelope.excess (stable p ha hp) T x = -sdim ((stable p ha hp).envelope (point x)) :=
  OwnEnvelope.excess_of_arithmetic_specials (stable p ha hp) T (principal_full_specials hp ha L h hq hw ht)

theorem principal_full_drops (hw : T.weight = 0) (ht : T.FullMonodromyLie (obj p hp).smooth z)
    (Y : Subvariety (obj p hp).X) {k : ℤ} (hk : 0 < k) : OwnEnvelope.drops (stable p ha hp) T Y k = ∅ :=
  drops_empty (stable p ha hp) (principal_full_specials hp ha L h hq hw ht) Y hk

end
end ZilberPink.Coordinates.SpinSweep
