import ZilberPink.PolarizedTransitions

/-!
# Closure at regular image points

A regular germ agrees locally with its topological closure.
Open slice charts transfer this property to the polarized quotient.
-/

namespace ZilberPink.ComplexGerms.RegularAt

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {S T : Set E} {x : E} {k : ℕ}

theorem eventually_mem_of_mem_closure (h : RegularAt S x k) :
    ∀ᶠ y in 𝓝 x, y ∈ closure S → y ∈ S := by
  obtain ⟨ψ, q, hψ, hq, h₀, hl, hr⟩ := h
  have hc : q x = 0 := by simpa only [h₀] using hl.self_of_nhds.2
  have ht : Tendsto q (𝓝 x) (𝓝 0) := by simpa only [hc] using hq.continuousAt.tendsto
  filter_upwards [(hψ.comp_of_eq hq hc).eventually_analyticAt, ht.eventually hl,
    hr.eventually_nhds] with y ha hl hr hy
  have he : ψ (q y) = y := tendsto_nhds_unique_of_frequently_eq ha.continuousAt.tendsto tendsto_id
    (((mem_closure_iff_frequently.mp hy).and_eventually hr).mono fun _ hz => hz.2 hz.1)
  exact he ▸ hl.1

theorem of_subset_closure (h : RegularAt S x k) (hs : S ⊆ T) (ht : T ⊆ closure S) :
    RegularAt T x k := by
  have he := h.eventually_mem_of_mem_closure
  obtain ⟨ψ, q, hψ, hq, h₀, hl, hr⟩ := h
  exact ⟨ψ, q, hψ, hq, h₀, hl.mono fun _ hv => ⟨hs hv.1, hv.2⟩,
    (hr.and he).mono fun _ hy hm => hy.1 (hy.2 (ht hm))⟩

end ZilberPink.ComplexGerms.RegularAt

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {C : polarizedFrames w a Q} {U : Set (Mat r)}
  {A : Set (PolarizedQuotient w a Q Γ)} {x : PolarizedQuotient w a Q Γ} {k : ℕ}

theorem IsSliceChart.slicePreimage_closure_subset (h : IsSliceChart Γ C U) :
    slicePreimage Γ C U (closure A) ⊆ closure (slicePreimage Γ C U A) :=
  (image_mono h.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage).trans
    (image_closure_subset_closure_image continuous_subtype_val)

theorem RegularInSlice.eventually_mem_of_mem_closure (h : RegularInSlice A x k) :
    ∀ᶠ y in 𝓝 x, y ∈ closure A → y ∈ A := by
  obtain ⟨C, U, R, hC, rfl, hs⟩ := h
  have ht := (continuous_subtype_val.tendsto R).eventually hs.eventually_mem_of_mem_closure
  filter_upwards [hC.isOpenEmbedding.isOpenMap.image_mem_nhds ht] with y hy hm
  obtain ⟨T, hT, rfl⟩ := hy
  obtain ⟨P, hp, he⟩ := hT (hC.slicePreimage_closure_subset ⟨T, hm, rfl⟩)
  have he' : P = T := Subtype.ext he
  exact he' ▸ hp

/-- Topological closure preserves regularity at points with regular image germs. -/
theorem RegularInSlice.closure (h : RegularInSlice A x k) : RegularInSlice (closure A) x k := by
  obtain ⟨C, U, R, hC, he, hs⟩ := h
  exact ⟨C, U, R, hC, he, hs.of_subset_closure (image_mono (preimage_mono subset_closure))
    hC.slicePreimage_closure_subset⟩

end ZilberPink.Coordinates.PolarizedQuotient
