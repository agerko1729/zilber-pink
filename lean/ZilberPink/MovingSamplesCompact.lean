import ZilberPink.PointMotionBoundary

/-!
# Compact chart balls at a varying separated center

The model can be noncompact. At negligible radii the affine
closure meets the ball only through actual points of the base.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}


variable [IrreducibleSpace X]

def chartBall (j : Fin n) (x : X) (r : ℝ) : Set M.Points :=
  {z | M.rep (M.value z) j ≠ 0 ∧ dist (M.chart j (M.value z)) (M.chart j x) ≤ r}

omit [IrreducibleSpace X] in
theorem interior_chartBall {x : X} {r : ℝ} {w : M.Points} (hw : M.rep (M.value w) j ≠ 0)
    (hd : dist (M.chart j (M.value w)) (M.chart j x) < r) :
    w ∈ interior (M.chartBall j x r) := by
  apply mem_interior_iff_mem_nhds.mpr
  have h := (M.continuousAt_chart hw).eventually (Metric.isOpen_ball.eventually_mem (Metric.mem_ball.mpr hd))
  filter_upwards [(M.isOpen_points_chart j).eventually_mem hw,h] with z hz hd
  exact ⟨hz,(Metric.mem_ball.mp hd).le⟩

theorem isCompact_chartBall {x : X} {r : ℝ} (hj : ∃ x ∈ (whole X : Set X), M.rep x j ≠ 0)
    (hh : ∀ v ∈ PrimeChart.locus (M.chartPrime j (whole X) hj),
      dist (M.chart j x) v ≤ r → v ∈ M.affinePiece j (whole X)) : IsCompact (M.chartBall j x r) := by
  classical
  let P := M.chartPrime j (whole X) hj
  let K := Metric.closedBall (M.chart j x) r ∩ PrimeChart.locus P
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (AffineZeroSet.locus P).isClosed
  have hv (v : K) : ∃ y, M.rep y j ≠ 0 ∧ M.chart j y = v.val := by
    obtain ⟨y,_,hy,he⟩ := hh v.val v.2.2 (by rw [dist_comm]; exact Metric.mem_closedBall.mp v.2.1)
    exact ⟨y,hy,he⟩
  choose f hf he using hv
  have hc : Continuous (M.point ∘ f) := by
    apply continuous_iff_continuousAt.mpr
    intro v U hU
    obtain ⟨W,hW,h⟩ := ((M.eventually_point_iff (f v) (· ∈ U)).mp hU).in_chart (hf v)
    change ∀ᶠ w in 𝓝 v, M.point (f w) ∈ U
    rw [he] at hW
    filter_upwards [continuous_subtype_val.continuousAt.eventually hW] with w hw
    exact h _ (hf _) ((he w).symm ▸ hw)
  have ht : M.chartBall j x r = range (M.point ∘ f) := by
    ext w
    constructor
    · rintro ⟨hw,hb⟩
      let v := M.chart j (M.value w)
      have hv : v ∈ K := ⟨Metric.mem_closedBall.mpr hb,fun p hp =>
        (M.mem_chartPrime _ _ _ _).mp hp _ (mem_univ _) hw⟩
      exact ⟨⟨v,hv⟩,congrArg M.point (eq_of_chart_eq (hf _) hw (he _))⟩
    rintro ⟨v,rfl⟩
    exact ⟨hf v,by change dist (M.chart j (f v)) _ ≤ _; rw [he]; exact Metric.mem_closedBall.mp v.2.1⟩
  letI := isCompact_iff_compactSpace.mp hK
  rw [ht]
  exact isCompact_range hc

variable {M} {b : ℕ → X} {g : ℝ}

theorem BaseSamples.compact_balls (h : M.BaseSamples L u g j Z b) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => M.chart j (b a) i)) {r : ℕ → ℝ} (hr : NegligibleNorm L u g r) :
    ∀ᶠ a in (L : Filter ℕ), IsCompact (M.chartBall j (b a) (r a)) := by
  obtain ⟨a,ha⟩ := h.mem.exists
  have hj : ∃ x ∈ (whole X : Set X), M.rep x j ≠ 0 := ⟨_,mem_univ _,ha.2⟩
  exact (h.ball_affinePiece hM hu hm hj hr).mono fun _ h => M.isCompact_chartBall hj h


end
end ZilberPink.Coordinates.ProjectiveModel
