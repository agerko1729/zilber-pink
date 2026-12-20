import ZilberPink.FrozenOneOptima
import ZilberPink.SlopeMonodromyDimension
import ZilberPink.PeriodOrderMoving

/-! Adjoining a summand of period dimension zero preserves every period dimension. -/

namespace ZilberPink.Coordinates.ShortPower

open Set Function ModelObj WeightedVariation
noncomputable section

variable {A B : ModelObj} {w : ℤ} {d : ℕ}


variable (V C : WeightedVariation A.M w)

theorem period_plus_fixed (hp : C.V.data.p (whole A.X) = 0) : (V.plus C).V.data.p = V.V.data.p := by
  apply (Variation.period_eq_iff_same_contractions A.smooth).mpr
  intro Y
  rw [←JointGrowth.slope_zero_iff,←JointGrowth.slope_zero_iff,JointGrowth.slope_plus_fixed V C hp Y.isIrreducible.1]

theorem period_fixed_plus (hp : C.V.data.p (whole A.X) = 0) : (C.plus V).V.data.p = V.V.data.p := by
  rw [←period_plus_fixed V C hp]
  have hs (U W : WeightedVariation A.M w) : (U.plus W).V.LocalHodgeRepresentation (W.plus U).V :=
    representation_pair (U.V.directSum_quotient_right W.V (U.weight.trans W.weight.symm)).representation
      (U.V.directSum_quotient_left W.V (U.weight.trans W.weight.symm)).representation
  exact funext fun Y => le_antisymm ((hs V C).period_le A.smooth Y) ((hs C V).period_le A.smooth Y)

theorem period_freeze (x : A.X) (Y : Subvariety A.X) : (V.freeze x).V.data.p Y = 0 :=
  congrArg (fun n : ℕ => (n:ℤ)) (period_zero_of_fixed_flags (V.freeze x).V Y (fun _ _ _ _ _ _ _ _ => rfl))

theorem period_frozenPair (x : A.X) : (V.V.frozenPair x).data.p = V.V.data.p :=
  period_fixed_plus V (V.freeze x) (period_freeze V x _)

end
end ZilberPink.Coordinates.ShortPower
