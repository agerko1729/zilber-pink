import ZilberPink.EmbeddedMarkerBound
import ZilberPink.HodgeProductWeightOne

/-!
# Zilber–Pink reduces to weight-one variations with closed period embeddings
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal

theorem WeightOnePointBound.arbitrary (h : WeightOnePointBound) {d r : ℕ}
    (p : PrimeChart.Pol d) (hp : p ≠ 0) (V : Variation (obj p hp).M r) : V.OpenPointBound := by
  let B := obj p hp
  letI := B.M.t1
  obtain ⟨W,hW⟩ := V.exists_weightOne_point_drops B.smooth
  obtain ⟨U,ho,hn,hb⟩ := h d p hp W
  refine ⟨U,ho,hn,fun x hx => ?_⟩
  have hh := hW x
  rw [Variation.domain_point,Variation.domain_point] at hh
  exact hh.trans (hb x hx)

theorem WeightOnePointBound.analytic (h : WeightOnePointBound) : AnalyticZilberPink := by
  apply analyticZilberPink_iff_polynomial.mpr
  intro d p hp B W _ _ _ _ _ _ _
  exact (pointBound_iff_polynomial p hp W.V).mp (h.arbitrary p hp W.V)

/-- All universal statements compared here remain open in the library.
The reduction requires no general existence of an algebraic period image. -/
theorem analyticZilberPink_iff_embeddedPoints : AnalyticZilberPink ↔ EmbeddedPointBound :=
  ⟨fun h => h.factored.embedded.points,fun h => h.weightOne.analytic⟩

theorem analyticZilberPink_iff_weightOnePoints : AnalyticZilberPink ↔ WeightOnePointBound :=
  analyticZilberPink_iff_embeddedPoints.trans embeddedPointBound_iff_weightOne

theorem analyticZilberPink_iff_embedded : AnalyticZilberPink ↔ EmbeddedWeightOneNonDensity :=
  ⟨fun h => h.factored.embedded,fun h => h.points.weightOne.analytic⟩

/-- Universal finiteness restricted to systems with supplied models
implies universal analytic finiteness, even for other systems. -/
theorem analyticZilberPink_iff_factored : AnalyticZilberPink ↔ FactoredZilberPink :=
  ⟨AnalyticZilberPink.factored,fun h => h.embedded.points.weightOne.analytic⟩

theorem factoredZilberPink_iff_degree : FactoredZilberPink ↔ PointDegreeBound :=
  analyticZilberPink_iff_factored.symm.trans analyticZilberPink_iff_degree
end
end ZilberPink.Coordinates
