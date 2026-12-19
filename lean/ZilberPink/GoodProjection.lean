import ZilberPink.ImageProjection

/-!
# Good projections for a finite presentation

Sample the maximal differential images on a countable dense
set in each parameter domain. Compactness turns isolation
at every central preimage into isolation on the image germ.
-/

namespace ZilberPink.Coordinates.CompactImagePresentation

open Filter Set Module Function TopologicalSpace
open scoped Topology

variable {n k : ℕ} {S : Set (Vec n)} {x : Vec n} (P : CompactImagePresentation S x k)
    {π : Vec n →L[ℂ] Vec k}

private theorem isolates_on_piece (i : P.I) (hi : (P.F i).Isolates π x) :
    ∀ᶠ y in 𝓝 x, y ∈ (P.F i).f '' P.K i → π y = π x → y = x := by
  let F := P.F i
  let B := {u ∈ P.K i | π (F.f u) = π x ∧ F.f u ≠ x}
  have hb : closure B ⊆ P.K i :=
    closure_minimal (fun _ h => h.1) (P.compact i).isClosed
  have hc : IsClosed (F.f '' closure B) :=
    (((P.compact i).of_isClosed_subset isClosed_closure hb).image_of_continuousOn
      (F.analytic.continuousOn.mono (hb.trans (P.subset i)))).isClosed
  have hx : x ∉ F.f '' closure B := by
    rintro ⟨t, ht, he⟩
    obtain ⟨u, hu, hh⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
      (hi t (P.subset i (hb ht)) he)).exists
    exact hu.2.2 (hh hu.2.1)
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy hm he
  obtain ⟨u, hu, rfl⟩ := hm
  by_contra hn
  exact hy ⟨u, subset_closure ⟨hu, he, hn⟩, rfl⟩

private theorem exists_sample (i : P.I) :
    ∃ T : Set (Vec (P.F i).d), T.Countable ∧ (P.F i).U ⊆ closure T ∧
      ∀ t ∈ T, t ∈ (P.F i).U ∧ finrank ℂ (fderiv ℂ (P.F i).f t).toLinearMap.range = k := by
  let A := {t ∈ (P.F i).U | finrank ℂ (fderiv ℂ (P.F i).f t).toLinearMap.range = k}
  obtain ⟨D, hc, hd⟩ := exists_countable_dense A
  have he : A ⊆ closure (Subtype.val '' D) := fun t ht =>
    image_closure_subset_closure_image continuous_subtype_val ⟨⟨t, ht⟩, hd _, rfl⟩
  refine ⟨Subtype.val '' D, hc.image _, ?_, fun _ ⟨t, _, he⟩ => he ▸ t.property⟩
  intro t ht
  apply closure_minimal he isClosed_closure
  exact mem_closure_iff_frequently.mpr
    (((P.full i t ht).and_eventually ((P.F i).isOpen.mem_nhds ht)).mono fun _ h => ⟨h.2, h.1⟩)

private theorem surjective_of_injOn {F : AnalyticImageMap n k} {t : Vec F.d} (ht : t ∈ F.U)
    (hr : finrank ℂ (fderiv ℂ F.f t).toLinearMap.range = k)
    (hi : InjOn π ((fderiv ℂ F.f t).toLinearMap.range : Set _)) :
    Surjective (fderiv ℂ (π ∘ F.f) t) := by
  let A := (fderiv ℂ F.f t).toLinearMap.range
  have hj : Injective (π.toLinearMap.domRestrict A) :=
    fun u v he => Subtype.ext (hi u.property v.property he)
  change Surjective (fderiv ℂ (π ∘ F.f) t).toLinearMap
  rw [← LinearMap.range_eq_top, F.range_projection π ht, ← LinearMap.range_domRestrict]
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hj, hr]
  simp

theorem exists_good_projection (h : k ≤ n) (T : Set (Submodule ℂ (Vec n))) (ht : T.Countable)
    (hd : ∀ B ∈ T, finrank ℂ B ≤ k) :
    ∃ π : Vec n →L[ℂ] Vec k, P.Good π ∧ ∀ B ∈ T, InjOn π (B : Set _) := by
  letI := P.finite
  choose D hc he hm using P.exists_sample
  let R := fun i t => (fderiv ℂ (P.F i).f t).toLinearMap.range
  let A := T ∪ ⋃ i, R i '' D i
  have hA : A.Countable := ht.union (countable_iUnion fun i => (hc i).image _)
  have hB : ∀ B ∈ A, finrank ℂ B ≤ k := by
    rintro B (hB | hB)
    · exact hd B hB
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hB
      exact (hm i t ht).2.le
  obtain ⟨π, hπ, hi⟩ := AnalyticImageMap.exists_projection P.F h x A hA hB
  refine ⟨π, ⟨?_, ?_⟩, fun B hB => hπ B (Or.inl hB)⟩
  · filter_upwards [P.covers, eventually_all.mpr (fun i => P.isolates_on_piece i (hi i))] with y hy hh hm
    obtain ⟨i, h⟩ := hy hm
    exact hh i h
  · intro i t ht
    refine (mem_closure_iff_frequently.mp (he i ht)).mono fun u hu => ?_
    exact surjective_of_injOn (hm i u hu).1 (hm i u hu).2 (hπ _ (Or.inr (mem_iUnion_of_mem i ⟨u, hu, rfl⟩)))

end ZilberPink.Coordinates.CompactImagePresentation
