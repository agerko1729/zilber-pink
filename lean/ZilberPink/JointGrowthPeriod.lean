import ZilberPink.JointGrowthDomain
import ZilberPink.MKPeriod
import ZilberPink.PeriodOrderRepresentation

/-!
# Period dimension as a lower bound on the growth of joint orbit ranks
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

theorem samples_period (L : List B.X) (Y : Subvariety B.X) : (samples W L).V.data.p Y = 0 := by
  have he (i x y : B.X) : (samples W L).V.H i x = (samples W L).V.H i y := by
    induction L with
    | nil => rfl
    | cons z L ih => exact congrArg (fun T => HodgeSum.block T (W.V.H z z)) ih
  change (maxRank _ ((samples W L).V.periodTest (Y : Set B.X)) : ℤ) = 0
  rw [period_zero_of_fixed_flags _ _ (fun i x _ y _ _ _ p => by rw [he i x y]),Nat.cast_zero]

theorem period_le_slope (Y : Subvariety B.X) : W.V.data.p Y ≤ slope W Y := by
  obtain ⟨L,hL⟩ := slope_attained W Y Y.isIrreducible.1
  let U := samples W L
  have hl : (adjoin W L).V.LocalHodgeRepresentation U.V :=
    (U.V.directSum_quotient_left W.V (U.weight.trans W.weight.symm)).representation
  have hr : (adjoin W L).V.LocalHodgeRepresentation W.V :=
    (U.V.directSum_quotient_right W.V (U.weight.trans W.weight.symm)).representation
  have h := hl.period_add_orbit_le_of_zero B.smooth (samples_period W L Y)
  have hp := hr.period_le B.smooth Y
  rw [← hL,width_domain,← samples_domain W L Y]
  exact le_sub_iff_add_le.mpr ((add_le_add_left hp _).trans h)

end
end ZilberPink.Coordinates.JointGrowth
