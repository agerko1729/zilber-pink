import ZilberPink.MatchSmallOrbit
import ZilberPink.ShortPowerElliptic

/-!
# Representations of elliptic Hodge structures at individual points
-/

namespace ZilberPink.Legendre.Factors

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates ModelObj ShortPower WeightedVariation
variable {A : ModelObj} {V : WeightedVariation A.M 0}

/-- The representation, the number of elliptic projections and even
the system supplying them may be chosen anew at each point. -/
def EllipticFiber (V : WeightedVariation A.M 0) (x : A.X) : Prop :=
  ∃ (B : ModelObj) (E : WeightedVariation B.M 1) (y : B.X) (k : ℕ) (u : Fin k → ℂ),
    Nonempty (Decomposition E.V.label (E.V.H y y) u) ∧
    ∃ φ, E.V.ChartRepresentation (V.V.pullback (B.M.regular_const A.M x)) y y φ y

abbrev endStandard := MovingField.adjoint (B:=line) standard

theorem EllipticFiber.shortMatch {x : A.X} (h : EllipticFiber V x) :
    ∃ j : ℕ, (j:ℤ) ≤ V.V.pointOrbitRank x ∧ ∃ b, V.OrbitMatch (origin.joint line endStandard j) x b := by
  obtain ⟨B,E,y,k,u,⟨H⟩,φ,hφ⟩ := h
  obtain ⟨b,hb⟩ := H.exists_orbitMatch (V:=E) (x:=y)
  let U := pullback (B.M.regular_const A.M x) V
  exact represented_match origin (B:=line) standard k U hb hφ

theorem matches_endStandard (h : ∀ x, EllipticFiber V x) : ShortPower.Matches V (B:=line) endStandard := by
  intro x
  obtain ⟨j,_,hm⟩ := (h x).shortMatch
  exact ⟨j,hm⟩

theorem finite_of_elliptic_fibers (h : ∀ x, EllipticFiber V x)
    (ha : V.V.data.a (whole A.X) ≤ 2) : V.V.FiniteOptima := by
  apply (matches_endStandard h).finite_of_orbit
  intro j hj
  apply (represents_endPower origin (B:=line) standard j).finiteOptima (origin.power line j).smooth
  have he : (origin.joint line standard j).V.data.a (whole _) ≤ 2 := by
    rw [standard_power_domain]
    exact hj.trans ha
  exact (standardParameters.power origin line j).finiteOptima_of_domain_le_two
    (external_regular origin line j (fun _ => line.M.regular_id)) he

theorem PointEllipticThrough.represented {d : ℕ} (h : PointEllipticThrough d)
    (hv : ∀ x, EllipticFiber V x) (hp : V.V.data.p (whole A.X) ≤ d) : V.V.FiniteOptima :=
  ((pointEllipticThrough_iff d).mp h).adjoint.finite hp (matches_endStandard hv)

end
end ZilberPink.Legendre.Factors
