import ZilberPink.ABOCover
import ZilberPink.GOCoordinates

/-!
# Coordinate divisors on a projective modification

Only local plots upstairs and a regular projection into
an ambient model are needed. The modification and local
coordinates may be complex.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology
noncomputable section

variable {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
    {m n : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {P : ProjectiveModel A n}

/-- Local plots with coordinate hyperplanes over the
complement of the given subset. -/
def HasCrossingCharts (N : ProjectiveModel Y m) (U : Set Y) : Prop :=
  ∀ y, ∃ (d k l : ℕ) (L : N.LocalPlot univ y l) (e : (Vec d × Vec k) ≃L[ℂ] Vec l),
    ∀ᶠ t in 𝓝 0, L.g (e t) ∈ U ↔ ∀ i, t.2 i ≠ 0

variable [IrreducibleSpace X] {f : X → A} {π : Y → A} (hf : M.SameCoordinates P f)

include hf in
theorem SameCoordinates.chart_mem_affinePiece_iff {j : Fin n} {v : A} (hj : P.rep v j ≠ 0) :
    P.chart j v ∈ M.affinePiece j (whole X) ↔ v ∈ range f := by
  constructor
  · rintro ⟨y,_,hy,he⟩
    exact ⟨y,eq_of_chart_eq ((hf.chart_ne_iff y j).mpr hy) hj ((hf.chart_eq j y).trans he)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,mem_univ _,(hf.chart_ne_iff y j).mp hj,(hf.chart_eq j y).symm⟩

include hf in
theorem boundaryCoordinates_of_crossings (hπ : N.RegularInCharts P π)
    (h : N.HasCrossingCharts (π ⁻¹' range f)) {g : X → Y} (hg : ∀ x, π (g x) = f x) (y : Y) :
    Nonempty (M.BoundaryCoordinates (N.point ∘ g) (N.point y)) := by
  obtain ⟨d,k,l,L,e,he⟩ := h y
  obtain ⟨j,hj,ha⟩ := hπ.preservesPlots L.plot
  let c := fun t : N.Points => e.symm (L.q (N.chart L.j (N.value t)))
  have hc : ContinuousAt c (N.point y) := e.symm.continuous.continuousAt.comp
    (L.analytic.continuousAt.comp_of_eq (N.continuousAt_chart (L.recovers.self (mem_univ _)).1) rfl)
  have hc₀ : c (N.point y) = 0 := by simp [c,L.origin]
  let F := fun t => P.chart j (π (L.g (e t)))
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
  refine ⟨⟨d,k,j,c,hc₀,hc,F,ha.comp_of_eq (e.analyticAt _) (map_zero e),?_,?_⟩⟩
  · filter_upwards [ht.eventually hj,he] with t hj he
    exact (hf.chart_mem_affinePiece_iff hj).trans he
  have hr := (N.eventually_point_iff y (fun t =>
    L.g (L.q (N.chart L.j (N.value t))) = N.value t)).mpr
      (L.recovers.mono fun _ h => (h (mem_univ _)).2)
  have hc' : Tendsto c (𝓝 (N.point y)) (𝓝 0) := by simpa only [hc₀] using hc.tendsto
  filter_upwards [hr,(ht.comp hc').eventually hj] with t hr hj x hx
  have hy : N.value t = g x := congrArg N.value hx.symm
  have hl : π (L.g (e (c t))) = f x := by
    unfold c
    rw [e.apply_symm_apply,hr,hy,hg]
  change P.rep (π (L.g (e (c t)))) j ≠ 0 at hj
  change M.rep x j ≠ 0 ∧ M.chart j x = P.chart j (π (L.g (e (c t))))
  rw [hl] at hj ⊢
  exact ⟨(hf.chart_ne_iff x j).mp hj,(hf.chart_eq j x).symm⟩

include hf in
theorem exists_boundary_cover_of_crossings (hπ : N.RegularInCharts P π)
    (hp : N.Projective) (hs : range f ⊆ range π) (h : N.HasCrossingCharts (π ⁻¹' range f)) :
    ∃ C : Finset M.BoundaryChart, ∀ y, ∃ D ∈ C, y ∈ D.covered := by
  choose g hg using fun x => hs (mem_range_self x)
  letI := N.compactSpace_points_iff.mpr hp.classicallyCompact
  exact exists_boundary_cover (fun y => boundaryCoordinates_of_crossings hf hπ h hg (N.value y))

end
end ZilberPink.Coordinates.ProjectiveModel
