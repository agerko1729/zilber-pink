import ZilberPink.SpinFieldThree
import ZilberPink.MatchingTensorFill
import ZilberPink.FrickeCartanTests
import ZilberPink.MovingFieldElliptic

/-!
# Arithmeticity in small rank and for a low-dimensional moving adjoint
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {A : ℂ → Mat r}

open Infinitesimal
variable (hP : ∀ t ∈ P, IsAlgebraic ℚ t)

private theorem period_zero (hp : V.data.p (whole (Space P)) = 0) :
    V.ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  intro Y hY
  by_cases he : Y = whole (Space P)
  · rw [he]
    exact (model P).definedOverAlgebraics_univ
  exact (hY _ (lt_of_le_of_ne (le_whole _) he) (V.group_eq_of_period_zero_smooth (smooth P) hp (le_whole Y)).symm).elim

include hP

theorem specials_three (hr : r = 3) : V.ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  subst r
  exact arithmetic_specials V hP

theorem moving_specials {z : Space P} (D : V.MonodromySplit (smooth P) z) (hs : D.s ≤ 5) :
    D.moving.variation.ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  by_cases hp : V.data.p (whole (Space P)) = 0
  · exact period_zero ((congrFun D.moving_period _).trans hp)
  have hn := V.monodromyDimension_ge_three (smooth P) (lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hp)) z
  have he := D.rank_eq
  have hd := V.monodromy_dimensions (smooth P) z
  exact specials_three hP (by omega)

theorem specials_filling {z : Space P} (hs : V.monodromyDimension z ≤ 5)
    (hf : V.data.a (whole (Space P)) ≤ V.data.p (whole (Space P))) :
    V.ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) z
  have h := D.orbit_eq_of_filling (B:=ClosedFamily.plane P) hf
  have he := D.moving.variation.special_eq_of_orbit_shift (smooth P) (c:=0)
    (fun Z => (congrFun h Z).trans (add_zero _).symm)
  intro Y hY
  exact moving_specials hP D (D.rank_eq.le.trans hs) Y (he.symm ▸ hY)

theorem specials_low_rank (hr : r ≤ 3) : V.ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  rcases hr.lt_or_eq with hr|hr
  · by_cases hp : V.data.p (whole (Space P)) = 0
    · exact period_zero hp
    have hi : 0 < V.data.p (whole (Space P)) := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hp)
    let z := ClosedFamily.mark (ScottMotion.defaultMark P)
    obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) z
    have hd := D.E.space.finrank_le
    rw [D.E.finrank_space,Module.finrank_pi,Fintype.card_fin,D.rank_eq] at hd
    have ha := V.domain_le_one_low_rank hr.le (whole (Space P))
    have hk : r * r ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
    exact specials_filling hP (z:=z) (by omega) (by omega)
  exact specials_three hP hr

end
end ZilberPink.Fuchsian.SpinSquare.PointField
