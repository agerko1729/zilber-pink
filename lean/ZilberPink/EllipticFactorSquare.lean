import ZilberPink.EllipticFactorPower
import ZilberPink.CorrespondencePointDefined

/-!
# Arithmeticity for all external powers of the Legendre square
-/

namespace ZilberPink.Legendre.PeriodSquare

open Set Coordinates
noncomputable section

def weightedPair : WeightedVariation M 1 := Factors.pair A B

def factors : Factors.Parameters weightedPair coords := Factors.pairParameters A B

variable (D : ModelObj) (k : ℕ)

theorem power_rank (x : (D.power plane k).X) :
    (D.joint plane weightedPair k).V.pointOrbitRank x =
      (Factors.parameterClasses (Factors.external D plane coords k x)).ncard :=
  (factors.power D plane k).rank x

variable (hD : D.M.StableOverAlgebraics) {Y : Subvariety (D.power plane k).X}
include hD

theorem power_rank_act (σ : ArithmeticAut) (x : (D.power plane k).X) :
    (D.joint plane weightedPair k).V.pointOrbitRank ((D.power_stable plane hD stable_plane k).act σ x) =
      (D.joint plane weightedPair k).V.pointOrbitRank x :=
  (factors.power D plane k).rank_act (D.power_stable plane hD stable_plane k)
    (Factors.external_act D plane hD stable_plane coords_act k) σ x

theorem power_special_defined (hY : Y ∈ (D.joint plane weightedPair k).V.data.special) :
    Chow.DefinedOverAlgebraics (D.power plane k).M.chow (Y : Set (D.power plane k).X) :=
  factors.power_special_defined D plane hD stable_plane coords_act k hY

theorem power_optimum_defined {S : Set (D.power plane k).X}
    (hS : Chow.DefinedOverAlgebraics (D.power plane k).M.chow S)
    (hY : Y ∈ optima (D.joint plane weightedPair k).V.data.e (inside S)) :
    Chow.DefinedOverAlgebraics (D.power plane k).M.chow (Y : Set (D.power plane k).X) :=
  factors.power_optimum_defined D plane hD stable_plane coords_act k hS hY

end
end ZilberPink.Legendre.PeriodSquare
