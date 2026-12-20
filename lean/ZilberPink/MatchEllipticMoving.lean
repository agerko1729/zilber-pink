import ZilberPink.MatchElliptic
import ZilberPink.MatchGeneratedPull

/-!
# Zilber–Pink in small orbit dimension from an elliptic comparison of the moving part
-/

namespace ZilberPink.Legendre.Factors

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates ModelObj ShortPower WeightedVariation
variable {A : ModelObj} {V : WeightedVariation A.M 0}

variable {r : ℕ} {U : Variation A.M r}

private theorem two_slots (j : ℕ) (hj : (j:ℤ) ≤ 2) : (origin.joint line endStandard j).V.FiniteOptima := by
  apply (represents_endPower origin (B:=line) standard j).finiteOptima (origin.power line j).smooth
  exact (standardParameters.power origin line j).finiteOptima_of_domain_le_two
    (external_regular origin line j (fun _ => line.M.regular_id)) (by rwa [standard_power_domain])

theorem finite_of_moving_match (h : MovingMatch (B:=line) U endStandard)
    (ha : U.data.a (whole A.X) ≤ 2) : U.FiniteOptima := h.finite_small ha two_slots

theorem finite_input_of_moving_match (h : MovingMatch (B:=line) U endStandard)
    {T : Set A.X} (hc : IsClosed T) (ha : ∀ x ∈ T, U.pointOrbitRank x ≤ 2) :
    (optima U.data.e (inside T)).Finite :=
  h.finite_input two_slots hc ha

theorem PointEllipticThrough.movingMatch {d : ℕ} (h : PointEllipticThrough d)
    (hm : MovingMatch (B:=line) U endStandard) (hp : U.data.p (whole A.X) ≤ d) : U.FiniteOptima :=
  ((pointEllipticThrough_iff d).mp h).adjoint.of_movingMatch hm hp

end
end ZilberPink.Legendre.Factors
