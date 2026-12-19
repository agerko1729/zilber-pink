import ZilberPink.LegendrePair
import ZilberPink.UpperChartsOrbit
import ZilberPink.CountableCurve

/-!
# Countably many elliptic parameters have a zero-dimensional period orbit
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

open AffineLine

def exceptional : Set ℂ :=
  {w | w ≠ 0 ∧ w ≠ 1 ∧ UpperCharts.QuadraticSlope ((Patch.pick w).value w)}

theorem Parameter.rank_zero [IrreducibleSpace X] (A : Parameter M) (x : X) :
    A.variation.pointOrbitRank x = 0 ↔ A.f x ∈ exceptional := by
  rw [A.charts.pointOrbitRank_zero_iff (A.charts.covers x)]
  exact ⟨fun h => ⟨A.nonzero x,A.ne_one x,h⟩,fun h => h.2.2⟩

theorem half_exceptional : (1/2:ℂ) ∈ exceptional := by
  have hn : (1/2:ℂ) ∉ twice := by norm_num [twice]
  have h := (usual.rank_zero _).mp (usual_orbitRank_half hn)
  change 1/2-0 ∈ exceptional at h
  rwa [sub_zero] at h

theorem two_exceptional : (2:ℂ) ∈ exceptional := by
  refine ⟨by norm_num,by norm_num,?_⟩
  have h := half_exceptional.2.2
  rw [show Patch.pick (1/2) = .middle by norm_num [Patch.pick]] at h
  rw [show Patch.pick 2 = .right by norm_num [Patch.pick]]
  change UpperCharts.QuadraticSlope (tau (T (S 2)))
  rw [show T (S 2) = 1/2 by norm_num [T,S]]
  exact h

theorem countable_exceptional : exceptional.Countable := by
  let V := usual.variation
  have hi : Injective (point : Space twice → Subvariety (Space twice)) :=
    fun _ _ he => singleton_injective (congrArg (fun Y : Subvariety (Space twice) => (Y : Set (Space twice))) he)
  apply (((countable_special twice V).preimage hi).image coord).mono
  intro w hw
  have hn : w ∉ twice := by simp [twice,hw.1,hw.2.1]
  let x := of w hn
  refine ⟨x,?_,rfl⟩
  have hz : V.pointOrbitRank x = 0 := (usual.rank_zero x).mpr (by
    change w-0 ∈ exceptional
    rwa [sub_zero])
  intro Y hY he
  have hu : Y = whole (Space twice) := by
    by_contra h
    obtain ⟨y,rfl⟩ := eq_point_of_lt_curve (smooth twice).1 (sdim_whole twice).le h
    have hx : x = y := mem_singleton_iff.mp (hY.le (mem_singleton x))
    exact hY.ne (congrArg point hx)
  subst Y
  have ha := V.domain_eq_of_analyticCover (analyticCover twice (whole _)) (le_whole (point x)) he.symm
  rw [V.domain_point,hz,usual_domain] at ha
  omega
end
end ZilberPink.Legendre
