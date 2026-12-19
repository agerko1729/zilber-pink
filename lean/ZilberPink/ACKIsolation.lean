import ZilberPink.ACKGlobal
import ZilberPink.ZNCircle
import ZilberPink.SmoothCurves

/-!
# Finiteness by isolation and continuation at each puncture

A proper analytic subset of a smooth projected
curve is locally isolated. It is finite if
membership continues along punctured disks
whenever the subset is met arbitrarily near zero.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open Set Filter Metric Energy.Hermitian
open scoped Topology

variable {T : Type} [TopologicalSpace T] {n : ℕ} {N : ProjectiveModel T n} {A : Set T}

private theorem disk_inter_finite (hi : ∀ y, N.Near y (fun z => z ∈ A → z = y)) {g : ℂ → T}
    (hg : ∀ t ∈ finiteEnd 0 1, N.HolomorphicCurveAt g t)
    (he : (∃ᶠ t in 𝓝[≠] (0:ℂ), g t ∈ A) → ∀ᶠ t in 𝓝[≠] (0:ℂ), g t ∈ A) :
    (g '' halfDisk ∩ A).Finite := by
  have hh (z : ℂ) (hz : z ∈ finiteEnd 0 1) : ∀ᶠ t in 𝓝 z, g t ∈ A → g t = g z :=
    (hg z hz).continuousAt.eventually ((N.eventually_point_iff (g z)
      (fun y => N.value y ∈ A → N.value y = g z)).mpr (hi _))
  have h₀ : ∃ y, ∀ᶠ t in 𝓝[≠] (0:ℂ), g t ∈ A → g t = y := by
    by_cases hf : ∃ᶠ t in 𝓝[≠] (0:ℂ), g t ∈ A
    · obtain ⟨s,hs,hu⟩ := PuncturedLine.puncturedRadius (he hf)
      let r := min s 1
      have hr : 0 < r := lt_min hs zero_lt_one
      let D := finiteEnd 0 r
      have hD : D ⊆ finiteEnd 0 1 := fun z hz => ⟨hz.1,hz.2.trans_le (min_le_right _ _)⟩
      have ha (z : D) : g z.val ∈ A := hu _ (by simpa using z.property.1)
        (by simpa using z.property.2.le.trans (min_le_left _ _))
      letI : PathConnectedSpace D := (EndAngle.finite_geometry 0 hr).connected
      have hl : IsLocallyConstant (fun z : D => g z.val) := by
        apply (IsLocallyConstant.iff_eventually_eq _).mpr
        intro z
        filter_upwards [(continuous_subtype_val.tendsto z).eventually (hh _ (hD z.property))] with y hy
        exact hy (ha y)
      obtain ⟨z⟩ := (inferInstance : Nonempty D)
      refine ⟨g z.val,?_⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr)] with t hn ht _
      have h : t ∈ D := ⟨by simpa using hn,by simpa using ht⟩
      exact hl.apply_eq_of_preconnectedSpace ⟨t,h⟩ z
    push Not at hf
    exact ⟨g 0,hf.mono fun _ h hm => (h hm).elim⟩
  obtain ⟨y,hy⟩ := h₀
  let q := Function.update g 0 y
  let U := fun z => {t | t ∈ halfDisk → g t ∈ A → g t = q z}
  have hc : ∀ z ∈ closedBall (0:ℂ) (1/2), U z ∈ 𝓝 z := by
    intro z hz
    by_cases hn : z = 0
    · subst z
      filter_upwards [eventually_nhdsWithin_iff.mp hy] with t ht hm ha
      exact (ht hm.1 ha).trans (show q 0 = y from Function.update_self ..).symm
    have hz' : z ∈ halfDisk := ⟨hn,by simpa using hz⟩
    filter_upwards [hh z (halfDisk_subset hz')] with t ht _ hm
    exact (ht hm).trans (Function.update_of_ne hn ..).symm
  obtain ⟨F,_,hF⟩ := (isCompact_closedBall (0:ℂ) (1/2)).elim_nhds_subcover U hc
  apply (F.finite_toSet.image q).subset
  rintro _ ⟨⟨z,hz,rfl⟩,ha⟩
  obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp (hF (show z ∈ closedBall (0:ℂ) (1/2) by simpa using hz.2))
  exact ⟨t,ht,(h hz ha).symm⟩

theorem finite_of_punctured_disks [IrreducibleSpace T] {P : Finset ℂ} (G : N.CurveProjection P)
    (ha : N.PlotAnalyticSet A) (hn : A ≠ univ)
    (he : ∀ g : ℂ → T, (∀ t ∈ finiteEnd 0 1, N.HolomorphicCurveAt g t) →
      (∃ᶠ t in 𝓝[≠] (0:ℂ), g t ∈ A) → ∀ᶠ t in 𝓝[≠] (0:ℂ), g t ∈ A) : A.Finite := by
  have hi (y : T) : N.Near y (fun z => z ∈ A → z = y) := by
    rcases ha.near_or_isolated G.smooth y with h | h
    · exact (hn (univ_subset_iff.mp (ha.subset_of_near (G.smooth.analyticCover N.classicallyConnected) (mem_univ _) h))).elim
    exact h
  obtain ⟨F,hF,hcov⟩ := G.finite_disk_cover
  have ht (g : ↥F) : (g.val '' halfDisk ∩ A).Finite :=
    disk_inter_finite hi (hF _ g.property) (he g.val (hF _ g.property))
  refine (finite_iUnion ht).subset fun y hy => ?_
  obtain ⟨g,hg,he⟩ := hcov y
  exact mem_iUnion.mpr ⟨⟨g,hg⟩,he,hy⟩

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection
