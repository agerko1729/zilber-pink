import ZilberPink.MatchSpinConclusion
import ZilberPink.MatchEllipticMoving

/-!
# Allowing fixed factors and arbitrary weights in orbit dimension at most two
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open AffineLine
variable {A : ModelObj} {V : Variation A.M r} {z : A.X} {D : V.MonodromySplit A.smooth z}

open Legendre.Factors

/-- If the moving orbit dimension is at most one, its spread already suffices.
Otherwise the two generic orbit dimensions agree, and the representation
forces equality of the orbit dimensions on all closed inputs. -/
theorem finite_of_moving_elliptic (h : ∀ x, EllipticFiber (A:=A) D.moving.weighted x)
    (ha : V.data.a (whole A.X) ≤ 2) : V.FiniteOptima :=
  finite_of_moving_match (A:=A) (U:=V) ⟨z,D,matches_endStandard h⟩ ha

theorem TernaryIdeals.movingMatch (h : TernaryIdeals D) (hi : NullIdeals D) :
    ShortPower.MovingMatch (A:=A) (B:=line) V endStandard :=
  ⟨z,D,matches_endStandard (fun x => (h.splitFiber hi x).elliptic)⟩

theorem TernaryIdeals.finite_of_period (h : TernaryIdeals D) (hi : NullIdeals D) {d : ℕ}
    (he : PointEllipticThrough d) (hp : V.data.p (whole A.X) ≤ d) : V.FiniteOptima :=
  he.movingMatch (h.movingMatch hi) hp

theorem TernaryIdeals.finite_le_two (h : TernaryIdeals D) (hi : NullIdeals D)
    (ha : V.data.a (whole A.X) ≤ 2) : V.FiniteOptima :=
  finite_of_moving_elliptic (fun x => (h.splitFiber hi x).elliptic) ha

theorem TernaryIdeals.zilberPink_le_two (h : TernaryIdeals D) (hi : NullIdeals D)
    (ha : V.data.a (whole A.X) ≤ 2) : V.PullbackZilberPink (A:=A) :=
  V.pullbackZilberPink_iff.mpr (h.finite_le_two hi ha)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
