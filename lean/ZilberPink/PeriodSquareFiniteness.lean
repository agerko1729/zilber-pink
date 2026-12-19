import ZilberPink.PeriodSquareOptima
import ZilberPink.PullbackZilberPink

/-!
# Arithmetic curves suffice for every smooth pullback of the Legendre square
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

local instance : T1Space Plane := M.t1

theorem finite_optima_iff (C : Subvariety Plane) :
    (optima pair.data.e (inside (C : Set Plane))).Finite ↔
      (sdim C ≤ 1 → pair.data.a C = 2 → ((C : Set Plane) ∩ simultaneous).Finite) := by
  constructor
  · intro h hd ha
    have hi : Injective (point : Plane → _) := fun x y he =>
      singleton_injective (congrArg (fun Z : Subvariety Plane => (Z : Set Plane)) he)
    refine (h.preimage hi.injOn).subset fun z hz => ?_
    have hn : point z ≠ C := by
      intro he
      rw [← he,pair.domain_point,(rank_zero_iff z).mpr hz.2] at ha
      omega
    have hl : point z ≤ C := singleton_subset_iff.mpr hz.1
    have ht := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne hl hn)
    have hp : 0 ≤ sdim (point z) := Int.natCast_nonneg _
    exact (proper_optimum_iff.mpr ⟨by omega,ha,z,hz,rfl⟩).1
  intro h
  by_cases hc : sdim C = 1 ∧ pair.data.a C = 2
  · refine (((h hc.1.le hc.2).image point).insert C).subset fun Z hz => ?_
    by_cases he : Z = C
    · exact Or.inl he
    exact Or.inr (proper_optimum_iff.mp ⟨hz,he⟩).2.2
  refine (finite_singleton C).subset fun Z hz => ?_
  change Z = C
  by_contra he
  obtain ⟨hd,ha,_⟩ := proper_optimum_iff.mp ⟨hz,he⟩
  exact hc ⟨hd,ha⟩

theorem arithmeticCurves_iff_finiteOptima : ArithmeticCurves ↔ pair.FiniteOptima := by
  constructor
  · intro h
    letI := M.noetherian
    exact finite_optima_inside_of_components pair.data.e (fun C =>
      (finite_optima_iff C).mpr (fun hd ha => h.finite hd ha))
  exact fun h C hd ha _ => (finite_optima_iff C).mp (h _ C.isClosed) hd ha

theorem arithmeticCurves_iff_pullbacks :
    ArithmeticCurves ↔ Variation.PullbackZilberPink (A := plane) pair :=
  arithmeticCurves_iff_finiteOptima.trans (Variation.pullbackZilberPink_iff (A := plane) pair).symm

end PeriodSquare
end
end ZilberPink.Legendre
