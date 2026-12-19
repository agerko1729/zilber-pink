import Mathlib.Topology.Baire.Lemmas
import ZilberPink.CorrespondenceRankGerm

/-!
# A countable collection of analytic equations on one neighborhood
-/

namespace ZilberPink.ComplexGerms

open Set Filter Metric
open scoped Topology

theorem exists_eventually_eq_zero_of_countable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {x : E} {I : Type*} [Countable I] (f : I → E → ℂ)
    (ha : ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℂ (f i) y) (he : ∀ᶠ y in 𝓝 x, ∃ i, f i y = 0) :
    ∃ i, ∀ᶠ y in 𝓝 x, f i y = 0 := by
  obtain ⟨r,hr,hB⟩ := nhds_basis_closedBall.mem_iff.mp (ha.and he)
  let B := closedBall x r
  let U := fun i => B ∩ f i ⁻¹' {0}
  have hu : ball x r ⊆ ⋃ i, U i := by
    intro y hy
    have h := ball_subset_closedBall hy
    obtain ⟨i,hi⟩ := (hB h).2
    exact mem_iUnion.mpr ⟨i,h,hi⟩
  have hn : ∃ i, ¬ IsMeagre (U i) := by
    by_contra! h
    exact not_isMeagre_of_isOpen isOpen_ball ⟨x,mem_ball_self hr⟩ ((isMeagre_iUnion h).mono hu)
  obtain ⟨i,hi⟩ := hn
  have hf : AnalyticOnNhd ℂ (f i) B := fun _ hy => (hB hy).1 i
  have hc : IsClosed (U i) := hf.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hne : (interior (U i)).Nonempty := by
    by_contra h
    apply hi
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense,hc.closure_eq]
    exact not_nonempty_iff_eq_empty.mp h
  obtain ⟨t,ht⟩ := hne
  have hz : f i =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with y hy
    exact hy.2
  have h := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_closedBall _ _).isPreconnected (interior_subset ht).1 hz
  exact ⟨i,Eventually.mono (closedBall_mem_nhds _ hr) fun _ hy => h hy⟩

end ZilberPink.ComplexGerms
