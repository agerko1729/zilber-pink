import ZilberPink.PeriodSquarePlane
import ZilberPink.GOTransport

/-!
# The joint domain on the elliptic square has dimension two
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

namespace PeriodSquare

def parameter {T : Type} [TopologicalSpace T] {m : ℕ} {N : ProjectiveModel T m}
    {j : T → Space twice} (hj : N.RegularInCharts L j) : Parameter N where
  f t := coord (j t)
  nonzero t h := coord_notMem (j t) (by rw [h]; simp [twice])
  ne_one t h := coord_notMem (j t) (by rw [h]; simp [twice])
  continuous := (continuous_subtype_val.comp (classicalLine twice).symm.continuous).comp hj.onPoints.continuous
  analytic d g hg := by
    have ha := usual.analytic d (j ∘ g) (hj.preservesPlots hg)
    change AnalyticAt ℂ (fun z => coord (j (g z)) - 0) 0 at ha
    simpa only [sub_zero,comp_def] using ha

def A : Parameter M := parameter (L.regular_fst L)
def B : Parameter M := parameter (L.regular_snd L)
def pair : Variation M 4 := A.variation.directSum B.variation rfl

theorem domain : pair.data.a (whole Plane) = 2 := by
  let h := of (1/2:ℂ) (F := twice) (by norm_num [twice])
  obtain ⟨y,_,hy⟩ := (usual.variation.domain_isGreatest (whole (Space twice))).1
  rw [usual_domain] at hy
  have hn : coord y ∉ exceptional := by
    intro he
    have hh := (usual.rank_zero y).mpr (show coord y - 0 ∈ exceptional by rwa [sub_zero])
    omega
  let x : Plane := ⟨h,y⟩
  let z : Plane := ⟨y,h⟩
  let Z := whole Plane
  have he : A.variation.pointOrbitRank x = 0 := (A.rank_zero x).mpr half_exceptional
  have ha := (A.variation.domain_isGreatest Z).2 ⟨z,mem_univ _,rfl⟩
  have hb := (pair.domain_isGreatest Z).2 ⟨x,mem_univ _,rfl⟩
  have hp : A.variation.pointOrbitRank z ≠ 0 := fun ht => hn ((A.rank_zero z).mp ht)
  have hq : pair.pointOrbitRank x ≠ 0 := fun ht =>
    hn ((B.rank_zero x).mp ((A.variation.directSum_zero_iff B.variation rfl x).mp ht).2)
  have hp' : 0 ≤ A.variation.pointOrbitRank z := Filtered.rank_nonneg _ _
  have hq' : 0 ≤ pair.pointOrbitRank x := Filtered.rank_nonneg _ _
  have hm : pair.pointOrbitRank x ≠ pair.data.a Z := by
    intro hh
    have hf : A.variation.pointOrbitRank x = A.variation.data.a Z :=
      (A.variation.directSum_quotient_left B.variation rfl).max_of_max smooth_plane (mem_univ _) hh
    omega
  have hh : pair.data.a Z ≤ A.variation.data.a Z + B.variation.data.a Z :=
    A.variation.directSum_domain_le B.variation rfl Z
  have h₁ := A.variation.domain_le_one_low_rank (by decide) Z
  have h₂ := B.variation.domain_le_one_low_rank (by decide) Z
  change pair.data.a Z = 2
  omega

end PeriodSquare
end
end ZilberPink.Legendre
