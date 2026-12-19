import ZilberPink.UpperChartsQuadratic
import ZilberPink.LegendrePeriod
import ZilberPink.EALow

/-!
# Elliptic orbit dimension and imaginary quadratic periods
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}

omit [IrreducibleSpace X] in
theorem UpperCharts.pointOrbitRank_zero_iff (U : UpperCharts M) {x i : X} (hi : x ∈ U.patch i) :
    U.variation.pointOrbitRank x = 0 ↔ UpperCharts.QuadraticSlope (U.value i x) := by
  rw [U.variation.chart_orbitRank hi,← UpperCharts.lie_iff_quadratic (U.pos i x hi)]
  let F := parabolicSpace U.variation.label (U.variation.H i x)
  let T := U.variation.chartLieSpace hi
  change Filtered.rank F T = 0 ↔ T ≤ F
  refine ⟨fun h => ?_,Filtered.rank_eq_zero_of_le⟩
  have he : T ⊓ F = T := Submodule.eq_of_le_of_finrank_le inf_le_left (by unfold Filtered.rank at h;omega)
  exact inf_eq_left.mp he

theorem Variation.directSum_zero_iff (V : Variation M r) (W : Variation M s) (hw : V.weight = W.weight) (x : X) :
    (V.directSum W hw).pointOrbitRank x = 0 ↔ V.pointOrbitRank x = 0 ∧ W.pointOrbitRank x = 0 := by
  letI := M.t1
  have hl := (V.directSum_quotient_left W hw).orbit_le (point x)
  have hr := (V.directSum_quotient_right W hw).orbit_le (point x)
  have hh := V.directSum_domain_le W hw (point x)
  simp only [Variation.domain_point] at hl hr hh
  have ha : 0 ≤ V.pointOrbitRank x := Filtered.rank_nonneg _ _
  have hb : 0 ≤ W.pointOrbitRank x := Filtered.rank_nonneg _ _
  omega

end
end ZilberPink.Coordinates

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

omit [IrreducibleSpace X] in
theorem Parameter.orbitRank_half (A : Parameter M) {x : X} (hx : A.f x = 1/2) :
    A.variation.pointOrbitRank x = 0 := by
  apply (A.charts.pointOrbitRank_zero_iff (A.charts.covers x)).mpr
  change QuadraticSlope ((Patch.pick (A.f x)).value (A.f x))
  have hm : Patch.pick (1/2) = Patch.middle := by norm_num [Patch.pick]
  rw [hx,hm]
  change QuadraticSlope (tau (1/2))
  have he : tau (1/2) = Complex.I := by
    rw [tau,show 1 - (1/2 : ℂ) = 1/2 by norm_num,div_self (K_ne cut_half.1),mul_one]
  rw [he]
  exact ⟨0,-1,by simp⟩

theorem usual_orbitRank_half (h : (1/2 : ℂ) ∉ twice) :
    usual.variation.pointOrbitRank (AffineLine.of (1/2) h) = 0 :=
  usual.orbitRank_half (sub_zero _)

theorem Parameter.directSum_zero_iff (A B : Parameter M) {x i j : X}
    (hi : x ∈ A.charts.patch i) (hj : x ∈ B.charts.patch j) :
    (A.variation.directSum B.variation rfl).pointOrbitRank x = 0 ↔
      QuadraticSlope (A.charts.value i x) ∧ QuadraticSlope (B.charts.value j x) :=
  (A.variation.directSum_zero_iff B.variation rfl x).trans
    (and_congr (A.charts.pointOrbitRank_zero_iff hi) (B.charts.pointOrbitRank_zero_iff hj))

end
end ZilberPink.Legendre
