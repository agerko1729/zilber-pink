import ZilberPink.SpinFieldPoint
import ZilberPink.SpinFullCurve
import ZilberPink.ArithmeticGainDrops
import ZilberPink.UpperChartsArithmeticPoints
import ZilberPink.ArithmeticLine

/-!
# Every special subvariety for a ternary variation on an arithmetic punctured line is arithmetic
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3} {C : Realization V A}

open Infinitesimal
variable (V : Variation (model P) 3) (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (i : Space P)
include hP

theorem algebraic_of_drop (hp : 0 < V.data.p (whole (Space P)))
    (h : V.pointOrbitRank i < V.data.a (whole (Space P))) : IsAlgebraic ℚ (coord i) := by
  obtain ⟨m,hw,hs⟩ := exists_shift hp
  obtain ⟨_,_,_,hg⟩ := exists_good hP hw hs (hp.trans_le (V.period_le_shift m _))
  exact hg.algebraic ((V.drop_three_iff hp m i).mp h)

theorem algebraic_of_special (h : point i ∈ V.data.special) : IsAlgebraic ℚ (coord i) := by
  have hn : point i ≠ whole (Space P) := by
    intro he
    have h₀ : sdim (point i) = 0 := (ClosedFamily.plane P).point_dim i
    rw [he,sdim_whole P] at h₀
    omega
  have hl := lt_of_le_of_ne (le_whole _) hn
  have hp : 0 < V.data.p (whole (Space P)) := by
    by_contra! hh
    exact h _ hl (V.group_eq_of_period_zero_smooth (smooth P)
      (hh.antisymm (Int.natCast_nonneg _)) hl.le).symm
  exact algebraic_of_drop V hP i hp
    ((V.special_point_iff_orbit_drop_curve (smooth P) (sdim_whole P).le hp i).mp h)

theorem arithmetic_specials : V.ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  intro Y hY
  by_cases he : Y = whole (Space P)
  · rw [he]
    exact (model P).definedOverAlgebraics_univ
  obtain ⟨x,rfl⟩ := eq_point_of_lt_curve ((model P).height_lt_top _) (sdim_whole P).le he
  exact (singleton_defined_iff (stable_of_algebraic hP) x).mpr (algebraic_of_special V hP x hY)

end
end ZilberPink.Fuchsian.SpinSquare.PointField
