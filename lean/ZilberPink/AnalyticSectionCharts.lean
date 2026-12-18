import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Compactness.Lindelof
import ZilberPink.Base
import ZilberPink.ConstantRank
import ZilberPink.FlagRank

namespace ZilberPink.Coordinates

open Filter Module Set
open scoped Topology

variable {d n : ℕ} {U : Set (Vec d)} {F : Vec d → Vec n}

private theorem exists_regular_minor (hu : U.Nonempty) (ha : AnalyticOnNhd ℂ F U) :
    ∃ h : Vec d → ℂ, AnalyticOnNhd ℂ h U ∧ (∃ x ∈ U, h x ≠ 0) ∧
      ∀ x ∈ U, h x ≠ 0 → ∀ y ∈ U, finrank ℂ (fderiv ℂ F y).toLinearMap.range ≤
        finrank ℂ (fderiv ℂ F x).toLinearMap.range := by
  classical
  let A := fun t => LinearMap.toMatrix' (fderiv ℂ F t).toLinearMap
  have he (t) : (A t).rank = finrank ℂ (fderiv ℂ F t).toLinearMap.range := by
    have h : (A t).mulVecLin = (fderiv ℂ F t).toLinearMap :=
      LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
    change finrank ℂ (A t).mulVecLin.range = _
    rw [h]
  have hm (i j) : AnalyticOnNhd ℂ (fun t => A t i j) U := by
    intro t ht
    let v : Vec d := Pi.single j 1
    have hv : AnalyticAt ℂ (fun y => fderiv ℂ F y v) t :=
      ((ContinuousLinearMap.apply ℂ (Vec n) v).analyticAt _).comp (ha t ht).fderiv
    exact analyticAt_pi_iff.mp hv i
  let P := fun k => ∃ x ∈ U, (A x).rank = k
  obtain ⟨z, hz⟩ := hu
  obtain ⟨u, hu, hk⟩ := Nat.findGreatest_spec (A z).rank_le_width
    (show P (A z).rank from ⟨z, hz, rfl⟩)
  obtain ⟨i, j, h⟩ := (FlagRank.rank_iff_minor (A u) (A u).rank).mp le_rfl
  refine ⟨fun t => ((A t).submatrix i j).det, ?_, ⟨u, hu, h⟩, ?_⟩
  · intro t ht
    simp_rw [Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.mul analyticAt_const
    exact Finset.analyticAt_fun_prod _ fun l _ => hm (i (σ l)) (j l) t ht
  · intro x _ hx y hy
    rw [← he, ← he]
    apply le_trans _ ((FlagRank.rank_iff_minor (A x) (A u).rank).mpr ⟨i, j, hx⟩)
    rw [hk]
    exact Nat.le_findGreatest (A y).rank_le_width (show P (A y).rank from ⟨y, hy, rfl⟩)

private theorem exists_compact_section (ho : IsOpen U) (ha : AnalyticOnNhd ℂ F U)
    {x : Vec d} (hx : x ∈ U)
    (hr : ∀ y ∈ U, finrank ℂ (fderiv ℂ F y).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ F x).toLinearMap.range) :
    ∃ c : (Vec n → Vec d) × Set (Vec n), F ⁻¹' c.2 ∈ 𝓝 x ∧
      IsCompact c.2 ∧ AnalyticOnNhd ℂ c.1 c.2 ∧ MapsTo c.1 c.2 U ∧ ∀ y ∈ c.2, F (c.1 y) = y := by
  obtain ⟨P, g, hg, hgx, _, he⟩ := ConstantRank.exists_slice (ha x hx)
    (mem_of_superset (ho.mem_nhds hx) hr)
  let s := g ∘ P
  have hs : AnalyticAt ℂ s (F x) := hg.comp (P.analyticAt _)
  have hsx : s (F x) = x := hgx
  have hsu : ∀ᶠ y in 𝓝 (F x), s y ∈ U :=
    hs.continuousAt (ho.mem_nhds (by rwa [hsx]))
  have h : ∀ᶠ z in 𝓝 x, z ∈ U ∧ AnalyticAt ℂ s (F z) ∧ s (F z) ∈ U ∧ F (s (F z)) = F z := by
    filter_upwards [ho.mem_nhds hx, (ha x hx).continuousAt.eventually hs.eventually_analyticAt,
      (ha x hx).continuousAt.eventually hsu, he] with z hz hsa hsz hez
    exact ⟨hz, hsa, hsz, hez.symm⟩
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let B := Metric.closedBall x ε
  have hB : B ⊆ U := fun _ hy => (hb hy).1
  refine ⟨(s, F '' B), mem_of_superset (Metric.closedBall_mem_nhds x hε) (subset_preimage_image F B),
    (isCompact_closedBall x ε).image_of_continuousOn (ha.continuousOn.mono hB), ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hb hy).2.1
  · rintro _ ⟨y, hy, rfl⟩
    exact (hb hy).2.2.1
  · rintro _ ⟨y, hy, rfl⟩
    exact (hb hy).2.2.2

theorem exists_regular_sections (ho : IsOpen U) (hu : U.Nonempty) {F : Vec d → Vec n}
    (ha : AnalyticOnNhd ℂ F U) :
    ∃ (h : Vec d → ℂ) (C : Set ((Vec n → Vec d) × Set (Vec n))),
      AnalyticOnNhd ℂ h U ∧ (∃ x ∈ U, h x ≠ 0) ∧ C.Countable ∧
      (∀ c ∈ C, IsCompact c.2 ∧ AnalyticOnNhd ℂ c.1 c.2 ∧ MapsTo c.1 c.2 U ∧
        ∀ y ∈ c.2, F (c.1 y) = y) ∧
      F '' {x ∈ U | h x ≠ 0} ⊆ ⋃ c ∈ C, c.2 := by
  obtain ⟨h, hh, hn, hm⟩ := exists_regular_minor hu ha
  let S := {x ∈ U | h x ≠ 0}
  choose c hc hc' using fun x : S => exists_compact_section ho ha x.property.1
    (hm x x.property.1 x.property.2)
  obtain ⟨T, hT, ht⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover'
    (fun x hx => F ⁻¹' (c ⟨x, hx⟩).2) (fun x hx => hc ⟨x, hx⟩)
  refine ⟨h, c '' T, hh, hn, hT.image c, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact hc' x
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨c z, ⟨z, hz, rfl⟩, hzx⟩

end ZilberPink.Coordinates
