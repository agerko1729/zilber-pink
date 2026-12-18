import Mathlib.Topology.DiscreteSubset
import ZilberPink.AffineLine
import ZilberPink.CompactCurve
import ZilberPink.GeometryDimensions
import ZilberPink.SpecialComponent

/-!
# Countability of special subvarieties on smooth curves

A proper analytic subset of a covered smooth curve has isolated
points. Its images in the finitely many standard affine charts are
discrete in second-countable spaces. This gives countability even
on a noncompact curve. Each proper special subvariety is a point in
one of countably many proper transported loci. Their local analytic
equations suffice, without any assumption of Zariski closedness.
-/

namespace ZilberPink.Coordinates

open Set TopologicalSpace
open scoped Topology

namespace ProjectiveModel

/-- Local isolation only at the points of the set suffices. -/
theorem countable_of_near_isolated {X : Type*} [TopologicalSpace X] {n : ℕ}
    (M : ProjectiveModel X n) {A : Set X}
    (h : ∀ x ∈ A, M.Near x (fun y => y ∈ A → y = x)) : A.Countable := by
  let S (j : Fin n) := {x | x ∈ A ∧ M.rep x j ≠ 0}
  have hs (j : Fin n) : (S j).Countable := by
    have hi : InjOn (M.chart j) (S j) := by
      intro x hx y hy he
      obtain ⟨U, hU, hu⟩ := (h y hy.1).in_chart hy.2
      exact hu x hx.2 (he.symm ▸ mem_of_mem_nhds hU) hx.1
    apply countable_of_injective_of_countable_image hi
    let T := M.chart j '' S j
    haveI : DiscreteTopology T := by
      apply discreteTopology_subtype_iff'.mpr
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨U, hU, hu⟩ := (h x hx.1).in_chart hx.2
      obtain ⟨O, hoU, ho, hxo⟩ := mem_nhds_iff.mp hU
      refine ⟨O, ho, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hxo, ⟨x, hx, rfl⟩⟩)⟩
      rintro _ ⟨hyo, y, hy, rfl⟩
      exact congrArg (M.chart j) (hu y hy.2 (hoU hyo) hy.1)
    change Countable T
    exact separableSpace_iff_countable.mp inferInstance
  apply (countable_iUnion hs).mono
  intro x hx
  obtain ⟨j, hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  exact mem_iUnion.mpr ⟨j, hx, hj⟩

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem PlotAnalyticSet.countable_of_curve {A : Set X} (hA : M.PlotAnalyticSet A)
    (hs : M.SmoothOfDim 1) (hc : AnalyticCover M univ) (hne : A ≠ univ) : A.Countable := by
  apply M.countable_of_near_isolated
  intro x _
  rcases hA.near_or_isolated hs x with h | h
  · exact (hne (univ_subset_iff.mp (hA.subset_of_near hc (mem_univ x) h))).elim
  · exact h

end ProjectiveModel

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n}

/-- Countability in arbitrary rank on a smooth curve with an
analytic cover. Compactness and arithmetic estimates are unnecessary. -/
theorem Variation.countable_special_curve (V : Variation M r) (hs : M.Smooth)
    (hd : sdim (whole X) = 1) (hc : AnalyticCover M univ) : V.data.special.Countable := by
  letI := M.t1
  have hdim : (Order.height (whole X)).toNat = 1 := by
    unfold sdim at hd
    exact_mod_cast hd
  have hs' : M.SmoothOfDim 1 := hdim ▸ hs.2
  let S := {A : Set X | (∃ i x, x ∈ V.patch i ∧ A = V.transported i (V.markedGroup i x)) ∧ A ≠ univ}
  have hS : S.Countable := V.countable_transported.mono (fun _ h => h.1)
  have hU : (⋃₀ S).Countable := by
    apply hS.sUnion
    rintro _ ⟨⟨i, x, hx, rfl⟩, hne⟩
    exact ProjectiveModel.PlotAnalyticSet.countable_of_curve (V.analytic_transported hx) hs' hc hne
  apply ((hU.image point).insert (whole X)).mono
  intro Z hz
  by_cases he : Z = whole X
  · exact Or.inl he
  obtain ⟨i, x, hx, hZA, hm⟩ :=
    (V.special_iff_exists_maximal_transported (ProjectiveModel.analyticCover_of_dim_le_one hs hd.le hc)).mp hz
  let A := V.transported i (V.markedGroup i x)
  have hne : A ≠ univ := by
    intro heq
    have hwhole : whole X ∈ inside A := by rw [heq]; exact subset_univ _
    exact hm (whole X) hwhole (lt_of_le_of_ne (le_whole Z) he)
  obtain ⟨y, rfl⟩ := eq_point_of_lt_curve hs.1 hd.le he
  exact Or.inr ⟨y, ⟨A, ⟨⟨i, x, hx, rfl⟩, hne⟩, hZA (mem_singleton y)⟩, rfl⟩

/-- Arbitrary rank and any finite set of punctures, including none. -/
theorem AffineLine.countable_special (F : Finset ℂ) (V : Variation (AffineLine.model F) r) :
    V.data.special.Countable :=
  V.countable_special_curve (AffineLine.smooth F) (AffineLine.sdim_whole F)
    (AffineLine.analyticCover F (whole _))

end ZilberPink.Coordinates
