import ZilberPink.AnalyticZeroSet
import ZilberPink.PrimeChartPlot
import ZilberPink.ProjectiveDensity

/-!
# Immersed plots at smooth points

The coordinate section of a smooth projective model gives an
immersed plot through any prescribed point. On a locus defined
over the algebraic numbers, its local inverse recovers sufficiently
close specializations of the affine coordinates of nearby points.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}

/-- The inverse section provided by smoothness parametrizes the
whole base near the point and has injective differential. -/
theorem SmoothOfDim.immersedPlot [IrreducibleSpace X] (hs : M.SmoothOfDim d) (x : X) :
    Nonempty (M.ImmersedPlot (whole X) x d) := by
  obtain ⟨j, hj, idx, s, ha, he, hn⟩ := hs x
  have h : ∃ y ∈ (whole X : Set X), M.rep y j ≠ 0 := ⟨x, Set.mem_univ _, hj⟩
  let u := M.chart j x ∘ idx
  let g := fun t => s (u + t)
  have hu : AnalyticAt ℂ (fun t : Vec d => u + t) 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun t : Vec d => u + t) (𝓝 0) (𝓝 u) := by
    simpa only [add_zero] using hu.continuousAt.tendsto
  apply M.immersedPlot_of_chart (h := h) hj
  refine ⟨idx, g, ha.comp_of_eq hu (add_zero u), ?_, ?_, ?_, ?_⟩
  · simpa only [g, add_zero] using hn.self.2
  · exact (ht.eventually he).mono fun _ hy => hy.1
  · filter_upwards [ht.eventually he] with t hst
    obtain ⟨y, hy, hy'⟩ := hst.2
    exact M.affinePiece_subset j (whole X) h ⟨y, Set.mem_univ _, hy, hy'⟩
  · obtain ⟨U, hU, hr⟩ := hn.in_chart hj
    filter_upwards [M.eventually_affinePiece j (whole X) h hj, hU] with w hw hwU hl
    obtain ⟨y, _, hy, rfl⟩ := hw hl
    change s (u + (M.chart j y ∘ idx - u)) = M.chart j y
    rw [add_sub_cancel]
    exact (hr y hy hwU).2

namespace ImmersedPlot

variable {x : X} {Z : Subvariety X}

/-- The neighborhood of the specialization may depend on its
initial point. Both points use the original chart and inverse. -/
theorem recover_specializes_of_defined (L : M.ImmersedPlot Z x d)
    (hM : M.StableOverAlgebraics) (hZ : Chow.DefinedOverAlgebraics M.chow (Z : Set X)) :
    ∀ᶠ v in 𝓝 (M.chart L.j x), ∀ᶠ w in 𝓝 v, Specialization.Specializes v w →
      v ∈ M.affinePiece L.j Z → M.chart L.j (L.g (L.q w)) = w := by
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  obtain ⟨U, hU, hr⟩ := L.recovers.in_chart hj
  have hu : ∀ᶠ w in 𝓝 (M.chart L.j x), w ∈ U := hU
  filter_upwards [hu.eventually_nhds] with v hv
  by_cases h : v ∈ M.affinePiece L.j Z
  · obtain ⟨y, hy, hyj, rfl⟩ := h
    filter_upwards [hv, hM.eventually_chart_of_specializes hZ hy hyj] with w hw he hs _
    obtain ⟨z, hz, hzj, rfl⟩ := he hs
    rw [(hr z hzj hw hz).2]
  · exact Eventually.of_forall fun _ _ hv' => (h hv').elim

theorem recover_specializes [IrreducibleSpace X] (L : M.ImmersedPlot (whole X) x d)
    (hM : M.StableOverAlgebraics) :
    ∀ᶠ v in 𝓝 (M.chart L.j x), ∀ᶠ w in 𝓝 v, Specialization.Specializes v w →
      v ∈ M.affinePiece L.j (whole X) → M.chart L.j (L.g (L.q w)) = w := by
  apply L.recover_specializes_of_defined hM
  refine ⟨∅, by simp, ?_⟩
  ext y
  change y ∈ Set.univ ↔ y ∈ Set.univ ∧ ∀ f ∈ (∅ : Finset (MvPolynomial (Fin n) ℂ)), _
  simp

end ImmersedPlot
end ZilberPink.Coordinates.ProjectiveModel
