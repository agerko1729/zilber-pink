import ZilberPink.EllipticFactorProduct
import ZilberPink.EllipticFactorLine
import ZilberPink.EllipticFactorPeriod
import ZilberPink.FullPeriod

/-!
# Full period dimension on products of the elliptic line and square
-/

namespace ZilberPink.Legendre

open Set Coordinates
noncomputable section

namespace Factors

theorem separates_standard : Separates standard (values axis) := by
  intro x
  refine (parameter_near usual x).mono fun y hy he => ?_
  have h : AffineLine.coord y - 0 = AffineLine.coord x - 0 := hy he
  exact funext fun _ => sub_left_inj.mp h

variable (D : ModelObj) (k : ℕ)

theorem standard_power_period_bound (Y : Subvariety (D.power line k).X) :
    sdim Y ≤ sdim (whole D.X) + (D.joint line standard k).V.data.p Y :=
  separates_standard.power_period_bound D line
    (fun _ _ h => AffineLine.coord_injective (congrFun h 0)) k Y

theorem standard_power_period_of_special {Y : Subvariety (D.power line k).X}
    (hY : Y ∈ (D.joint line standard k).V.data.special) :
    (D.joint line standard k).V.data.p Y = (D.joint line standard k).V.data.a Y := by
  have he := (standard_power_special_iff_dimension D k Y).mp hY
  have hl := standard_power_period_bound D k Y
  have hu := (D.joint line standard k).V.period_le_domain Y
  omega

theorem standard_power_period : (D.joint line standard k).V.data.p (whole (D.power line k).X) = k :=
  (standard_power_period_of_special D k (Y := whole _) (fun Z h _ => h.not_ge (le_whole Z))).trans
    (standard_power_domain D k)

theorem standard_power_numerical_empty : (D.joint line standard k).V.data.numerical = ∅ :=
  numerical_empty_of_full _ ((standard_power_domain D k).trans (standard_power_period D k).symm).le

end Factors

namespace PeriodSquare

theorem separates_coords : Factors.Separates weightedPair coords := Factors.separates_pair A B

variable (D : ModelObj) (k : ℕ)

theorem power_period_bound (Y : Subvariety (D.power plane k).X) :
    sdim Y ≤ sdim (whole D.X) + (D.joint plane weightedPair k).V.data.p Y :=
  separates_coords.power_period_bound D plane (values_axes ▸ injective_axes) k Y

theorem power_period_of_special {Y : Subvariety (D.power plane k).X}
    (hY : Y ∈ (D.joint plane weightedPair k).V.data.special) :
    (D.joint plane weightedPair k).V.data.p Y = (D.joint plane weightedPair k).V.data.a Y := by
  have he := (power_special_iff_dimension D k Y).mp hY
  have hl := power_period_bound D k Y
  have hu := (D.joint plane weightedPair k).V.period_le_domain Y
  omega

theorem power_period : (D.joint plane weightedPair k).V.data.p (whole (D.power plane k).X) = k * 2 :=
  (power_period_of_special D k (Y := whole _) (fun Z h _ => h.not_ge (le_whole Z))).trans
    (power_domain D k)

theorem power_numerical_empty : (D.joint plane weightedPair k).V.data.numerical = ∅ :=
  numerical_empty_of_full _ ((power_domain D k).trans (power_period D k).symm).le

end PeriodSquare
end
end ZilberPink.Legendre
