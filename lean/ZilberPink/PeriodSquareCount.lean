import ZilberPink.PeriodSquareRank
import ZilberPink.CountableOptima
import ZilberPink.SmoothSpecial
import ZilberPink.PeriodGeometry

/-!
# Only countably many diagonal values lie on a proper off-diagonal special curve
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

open TopologicalSpace

def smallSpecial : Set (Subvariety Plane) := {Z | Z ∈ pair.data.special ∧ Z ≠ whole Plane}

theorem countable_smallSpecial : smallSpecial.Countable := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Plane)
  obtain ⟨Γ,hΓ,hl⟩ := pair.exists_arithmeticLevel smooth_plane z
  exact (pair.countable_special_smooth smooth_plane (pair.domainGeometry smooth_plane hΓ hl.domain).1).mono
    (fun _ h => h.1)

theorem rank_drop {x : Plane} (hx : pair.pointOrbitRank x ≤ 1) : ∃ Z ∈ smallSpecial, x ∈ (Z : Set Plane) := by
  letI := M.t1
  obtain ⟨Z,hz,hx',he⟩ := pair.exists_special_above smooth_plane.1 (point x)
  refine ⟨Z,⟨hz,?_⟩,hx' (mem_singleton x)⟩
  rintro rfl
  have ha := pair.domain_eq_of_analyticCover (smooth_plane.2.analyticCover M.classicallyConnected) hx' he.symm
  rw [pair.domain_point,domain] at ha
  omega

def diag : Set Plane := zeros (MvPolynomial.X 0 - MvPolynomial.X 1)

theorem mem_diag (z : Plane) : z ∈ diag ↔ coord z.fst = coord z.snd := by
  simp [diag,zeros,coords,sub_eq_zero]

theorem finite_diag {Z : Subvariety Plane} (hp : Z ≠ whole Plane) (hn : ¬(Z : Set Plane) ⊆ diag) :
    ((Z : Set Plane) ∩ diag).Finite := by
  letI := M.noetherian
  letI := M.t1
  have hc : IsClosed ((Z : Set Plane) ∩ diag) := Z.isClosed.inter (closed_zeros _)
  obtain ⟨S,hS,hs,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  have hz := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne (le_whole Z) hp)
  rw [dim_plane] at hz
  rw [he]
  apply hS.sUnion
  intro T ht
  let Y : Subvariety Plane := ⟨T,hir T ht,hs T ht⟩
  have hy : (Y : Set Plane) ⊆ (Z : Set Plane) ∩ diag := by rw [he]; exact subset_sUnion_of_mem ht
  have hd := sdim_strictMono smooth_plane.1 (show Y < Z from lt_of_le_of_ne
    (hy.trans inter_subset_left) (fun e => hn (e ▸ hy.trans inter_subset_right)))
  obtain ⟨u,hu⟩ := (hir T ht).1
  have hh : point u = Y := by
    by_contra h
    have hle : point u ≤ Y := singleton_subset_iff.mpr hu
    have hf := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne hle h)
    have hl : 0 ≤ sdim (point u) := Int.natCast_nonneg _
    omega
  exact (show {u} = T from congrArg (fun A : Subvariety Plane => (A : Set Plane)) hh) ▸ finite_singleton u

def intersectionValues : Set ℂ := ⋃ Z ∈ {Y ∈ smallSpecial | ¬(Y : Set Plane) ⊆ diag},
  (fun x : Plane => coord x.fst) '' ((Z : Set Plane) ∩ diag)

theorem countable_intersectionValues : intersectionValues.Countable :=
  (countable_smallSpecial.mono (fun _ h => h.1)).biUnion fun _ h => ((finite_diag h.1.2 h.2).image _).countable

end PeriodSquare
end
end ZilberPink.Legendre
