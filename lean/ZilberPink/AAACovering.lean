import ZilberPink.NPFiber

/-!
# A finite covering over the simple locus

Openness follows from the nearby lift of every point.
Closedness follows from upper semicontinuity of the
whole finite fiber. Local injectivity then gives evenly
covered neighborhoods.
-/

namespace ZilberPink.PrimeChart

open Set Filter Coordinates Topology
open scoped Topology

variable {n d : ℕ} (P : Spec n) [Algebra (Pol d) (Coord P)]
    [Algebra.IsIntegral (Pol d) (Coord P)] [IsScalarTower ℂ (Pol d) (Coord P)]
    [FaithfulSMul (Pol d) (Coord P)]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {W : Set (Vec d)}
    {c : Y → Vec n} {f : Y → W}

theorem covering_of_projection (hc : Continuous c) (hi : Function.Injective c)
    (hn : ∀ y : Y, ∀ S ∈ 𝓝 y, ∃ U ∈ 𝓝 (c y), c ⁻¹' U ⊆ S) (hf : Continuous f)
    (he : ∀ t : W, c '' (f ⁻¹' {t}) = projectionFiber P t.val)
    (hu : ∀ t : W, ∀ x ∈ projectionFiber P t.val, ∃ U ∈ 𝓝 x, ∀ᶠ v in 𝓝 t.val,
      (projectionFiber P v ∩ U).Subsingleton) :
    IsCoveringMap f ∧ Function.Surjective f ∧ ∀ t, (f ⁻¹' {t}).Finite := by
  have hl (y : Y) : c y ∈ projectionFiber P (f y).val := by rw [← he]; exact ⟨y,rfl,rfl⟩
  have hfin (t : W) : (f ⁻¹' {t}).Finite := by
    apply Set.Finite.of_finite_image _ hi.injOn
    rw [he]
    exact finite_projectionFiber P _
  have hsur : Function.Surjective f := by
    intro t
    have h := nonempty_projectionFiber P t.val
    rw [← he] at h
    obtain ⟨_,y,hy,_⟩ := h
    exact ⟨y,hy⟩
  have hOpen : IsOpenMap f := by
    intro S hS
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨U,hU,hsub⟩ := hn y S (hS.mem_nhds hy)
    obtain ⟨g,hg,hg'⟩ := hl y
    rw [← hg'] at hU
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hg.near_lift (coords P) hU)]
      with t ht
    obtain ⟨k,hk,hk'⟩ := ht
    have hc' : k ∘ coords P ∈ projectionFiber P t.val := ⟨k,hk,rfl⟩
    rw [← he] at hc'
    obtain ⟨z,hz,hz'⟩ := hc'
    exact ⟨z,hsub (show c z ∈ U from hz'.symm ▸ hk'),hz⟩
  have hClosed : IsClosedMap f := by
    intro S hS
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro t ht
    have h (g : Coord P →ₐ[ℂ] ℂ) (hg : Above g t.val) : g ∘ coords P ∈ interior (c '' S)ᶜ := by
      have hc' : g ∘ coords P ∈ projectionFiber P t.val := ⟨g,hg,rfl⟩
      rw [← he] at hc'
      obtain ⟨y,hy,hy'⟩ := hc'
      obtain ⟨U,hU,hsub⟩ := hn y _ (hS.isOpen_compl.mem_nhds (show y ∉ S from fun h => ht ⟨y,h,hy⟩))
      rw [← hy',mem_interior_iff_mem_nhds]
      exact mem_of_superset hU fun x hx ⟨z,hz,hz'⟩ => hsub (show c z ∈ U from hz'.symm ▸ hx) hz
    filter_upwards [continuous_subtype_val.continuousAt.eventually (upper_lift P isOpen_interior h)]
      with t ht
    rintro ⟨y,hy,rfl⟩
    obtain ⟨g,hg,hg'⟩ := hl y
    exact interior_subset (ht g hg) ⟨y,hy,hg'.symm⟩
  have hLocal : IsLocalHomeomorph f := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro y
    obtain ⟨U,hU,h⟩ := hu (f y) (c y) (hl y)
    have hh : ∀ᶠ z in 𝓝 y, c z ∈ U ∧ (projectionFiber P (f z).val ∩ U).Subsingleton :=
      (hc.continuousAt.eventually hU).and ((continuous_subtype_val.comp hf).continuousAt.eventually h)
    obtain ⟨B,hB,ho,hy⟩ := mem_nhds_iff.mp hh
    refine ⟨B,ho.mem_nhds hy,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨hf.comp continuous_subtype_val,?_,hOpen.comp ho.isOpenMap_subtype_val⟩⟩
    intro z w hzw
    change f z.val = f w.val at hzw
    exact Subtype.ext (hi ((hB z.property).2 ⟨hl z.val,(hB z.property).1⟩
      ⟨by rw [hzw]; exact hl w.val,(hB w.property).1⟩))
  refine ⟨fun t => hClosed.isEvenlyCovered_of_openPartialHomeomorph (hfin t) ?_,hsur,hfin⟩
  intro z _
  obtain ⟨e,he,he'⟩ := hLocal z
  exact ⟨e,he,he'.symm⟩

end ZilberPink.PrimeChart
