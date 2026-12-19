import ZilberPink.PeriodSquareArithmetic
import ZilberPink.CorrespondencePointClassification
import ZilberPink.Components

/-!
# The source defect and all proper optima on the Legendre square
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

local instance : T1Space Plane := M.t1

theorem nonneg_defect (Z : Subvariety Plane) : 0 ≤ pair.data.e Z := by
  change 0 ≤ pair.data.a Z - sdim Z
  by_cases hw : Z = whole Plane
  · rw [hw,domain,dim_plane,sub_self]
  have hd := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne (le_whole Z) hw)
  rw [dim_plane] at hd
  obtain ⟨z,_,he⟩ := (pair.domain_isGreatest Z).1
  have hn : 0 ≤ pair.pointOrbitRank z := Filtered.rank_nonneg _ _
  by_cases hz : pair.data.a Z = 0
  · obtain ⟨x,_,_,rfl⟩ := domain_zero_iff.mp hz
    have hh : sdim (point x) = 0 := plane.point_dim x
    omega
  omega

variable {C Z : Subvariety Plane}

/-- Only a nonspecial curve can have a proper optimum. Its proper optima are
precisely the pairs of simultaneous imaginary-quadratic marked periods. -/
theorem proper_optimum_iff :
    Z ∈ optima pair.data.e (inside (C : Set Plane)) ∧ Z ≠ C ↔
      sdim C = 1 ∧ pair.data.a C = 2 ∧ ∃ z ∈ (C : Set Plane) ∩ simultaneous, point z = Z := by
  constructor
  · rintro ⟨h,hn⟩
    have hl : Z < C := lt_of_le_of_ne h.1 hn
    have hd := sdim_strictMono smooth_plane.1 hl
    have hD : 0 ≤ sdim Z := Int.natCast_nonneg _
    have hu := pair.domain_mono (le_whole C)
    rw [domain] at hu
    have ht := h.2 C (show C ≤ C from le_rfl) hl
    change pair.data.a Z - sdim Z < pair.data.a C - sdim C at ht
    have he : 0 ≤ pair.data.a Z - sdim Z := nonneg_defect Z
    obtain ⟨z,hx,hy,hz⟩ := domain_zero_iff.mp (show pair.data.a Z = 0 by omega)
    have hw : z ∈ (Z : Set Plane) := by rw [hz]; exact rfl
    exact ⟨by omega,by omega,z,⟨h.1 hw,hx,hy⟩,hz.symm⟩
  rintro ⟨hd,ha,z,⟨hz,hr⟩,rfl⟩
  have hp : sdim (point z) = 0 := plane.point_dim z
  refine ⟨⟨singleton_subset_iff.mpr hz,fun Y hY hlt => ?_⟩,fun hh => ?_⟩
  · have he : Y = C := by
      by_contra hn
      have h₁ := sdim_strictMono smooth_plane.1 hlt
      have h₂ := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne (show Y ≤ C from hY) hn)
      omega
    change pair.data.a (point z) - sdim (point z) < pair.data.a Y - sdim Y
    rw [he,pair.domain_point,(rank_zero_iff z).mpr hr,hp,hd,ha]
    norm_num
  · rw [hh,hd] at hp
    omega

end PeriodSquare
end
end ZilberPink.Legendre
