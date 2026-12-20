import ZilberPink.SpinFieldSum

/-!
# All special subvarieties for two moving ternary systems on an arithmetic punctured line
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {W : Variation (model P) 3}
    {i : Space P} {k : Space P} {A A' : ℂ → Mat 3} {C : Realization V A} {C' : Realization W A'}
    {j l : Fin 3} {s t x y : ℂ} {R : RationalChange 3}

open Infinitesimal
variable {δ : ArithmeticDerivation} {B B' : ℂ → Mat 3}

theorem exists_good_zero (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hw : V.weight = 0)
    (hp : 0 < V.data.p (whole (Space P))) :
    ∃ (B : ℂ → Mat 3) (R : Realization V B) (k : Fin 3), Good R k := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Space P))
  have hh := V.polarized i i (V.covers i)
  rw [hw] at hh
  exact exists_good hP hw (shape_of_adjacent hh (V.adjacent_of_positive_period hp)) hp

theorem specials_pair (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hw : V.weight = 0) (hu : W.weight = 0)
    (hv : 0 < V.data.p (whole (Space P))) (hv' : 0 < W.data.p (whole (Space P))) :
    (V.directSum W (hw.trans hu.symm)).ArithmeticSpecials (B:=ClosedFamily.plane P) := by
  let U := V.directSum W (hw.trans hu.symm)
  intro Y hY
  by_cases he : Y = whole (Space P)
  · rw [he]
    exact (model P).definedOverAlgebraics_univ
  obtain ⟨x,rfl⟩ := eq_point_of_lt_curve ((model P).height_lt_top _) (sdim_whole P).le he
  have hp : 0 < U.data.p (whole (Space P)) := by
    by_contra! hh
    have hl := lt_of_le_of_ne (le_whole _) he
    exact hY _ hl (U.group_eq_of_period_zero_smooth (smooth P)
      (hh.antisymm (Int.natCast_nonneg _)) hl.le).symm
  obtain ⟨_,_,_,h⟩ := exists_good_zero hP hw hv
  obtain ⟨_,_,_,h'⟩ := exists_good_zero hP hu hv'
  exact (singleton_defined_iff (stable_of_algebraic hP) x).mpr (algebraic_sum h h'
    ((U.special_point_iff_orbit_drop_curve (smooth P) (sdim_whole P).le hp x).mp hY))

end
end ZilberPink.Fuchsian.SpinSquare.PointField
