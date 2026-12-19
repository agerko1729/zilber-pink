import ZilberPink.RegularSheets

/-!
# Dimension of a regular point under finite projection

Reordering the sheets near one fiber puts points of singleton
clusters arbitrarily close to each member of that fiber.
All regular local parametrizations there have the same dimension.
-/

namespace ZilberPink

open Set Filter Function Coordinates ComplexGerms
open scoped Topology

variable {n k d : ℕ} {S : Set (Vec n)} {x y : Vec n} {π : Vec n →L[ℂ] Vec k}

namespace ComplexGerms.RegularAt

theorem eventually_regularAt (h : RegularAt S y k) :
    ∀ᶠ z in 𝓝 y, z ∈ S → RegularAt S z k := by
  obtain ⟨ψ, q, hψ, hq, h₀, hl, hr⟩ := h
  have hq₀ : q y = 0 := h₀ ▸ hl.self_of_nhds.2
  have ht : Tendsto q (𝓝 y) (𝓝 0) := hq₀ ▸ hq.continuousAt.tendsto
  filter_upwards [hq.eventually_analyticAt, ht.eventually hψ.eventually_analyticAt,
    ht.eventually (eventually_eventually_nhds.mpr hl), eventually_eventually_nhds.mpr hr]
      with z hq hψ hl hr hz
  let a := fun t : Vec k => t + q z
  have ha : AnalyticAt ℂ a 0 := analyticAt_id.add analyticAt_const
  have ha₀ : a 0 = q z := zero_add _
  have hψ₀ : ψ (q z) = z := hr.self_of_nhds hz
  refine ⟨ψ ∘ a, fun w => q w - q z, hψ.comp_of_eq ha ha₀, hq.sub analyticAt_const,
    (congrArg ψ ha₀).trans hψ₀, ?_, ?_⟩
  · have ht : Tendsto a (𝓝 0) (𝓝 (q z)) := ha₀ ▸ ha.continuousAt.tendsto
    filter_upwards [ht.eventually hl] with t ht
    exact ⟨ht.1, by simp only [comp_apply, ht.2, a, add_sub_cancel_right]⟩
  simpa only [comp_apply, a, sub_add_cancel] using hr

private theorem dim_le (h : RegularAt S y k) (h' : RegularAt S y d) : k ≤ d := by
  obtain ⟨ψ, q, hψ, hq, h₀, hl, hr⟩ := h
  obtain ⟨φ, p, hφ, hp, h₀', hl', hr'⟩ := h'
  have hi := (tangent_of_parametrization hψ hq h₀ (hl.mono fun _ h => h.2) hr).1
  have hp₀ : p y = 0 := h₀' ▸ hl'.self_of_nhds.2
  have hh : (p ∘ ψ) 0 = 0 := (congrArg p h₀).trans hp₀
  have ht : Tendsto ψ (𝓝 0) (𝓝 y) := h₀ ▸ hψ.continuousAt.tendsto
  have he : ψ =ᶠ[𝓝 0] φ ∘ (p ∘ ψ) := by
    filter_upwards [hl, ht.eventually hr'] with t ht he
    exact (he ht.1).symm
  rw [he.fderiv_eq, fderiv_comp _ (hh.symm ▸ hφ.differentiableAt)
    (hp.comp_of_eq hψ h₀).differentiableAt] at hi
  have hb : Injective (fderiv ℂ (p ∘ ψ) 0).toLinearMap :=
    fun _ _ h => hi (congrArg (fderiv ℂ φ ((p ∘ ψ) 0)) h)
  simpa using LinearMap.finrank_le_finrank_of_injective hb

theorem dim_eq (h : RegularAt S y k) (h' : RegularAt S y d) : k = d :=
  (h.dim_le h').antisymm (h'.dim_le h)

end ComplexGerms.RegularAt

namespace Coordinates.ExtendedSheets

variable (L : ExtendedSheets S x π)

theorem frequently_regularAt (hy : y ∈ S ∩ L.V) (hu : π y ∈ L.U) :
    ∃ᶠ z in 𝓝 y, z ∈ S ∧ RegularAt S z k := by
  have h : y ∈ {z ∈ S ∩ L.V | π z = π y} := ⟨hy, rfl⟩
  rw [L.covers _ hu] at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨e, he, hc⟩ := L.exists_reordering (π y) hu
  let g := fun t => L.G (e t i) t
  have hg : g (π y) = y := by simpa [g, he] using hi
  have ht : Tendsto g (𝓝 (π y)) (𝓝 y) := by
    have ht := (hc i).tendsto
    change Tendsto g _ (𝓝 (g (π y))) at ht
    rwa [hg] at ht
  apply ht.frequently
  refine ((L.frequently_injective _ hu).and_eventually (L.open_U.eventually_mem hu)).mono ?_
  rintro t ⟨hi, ht⟩
  have hm := L.mem_fiber ht (e t i)
  have hπ : π (g t) = t := hm.2
  refine ⟨hm.1.1, L.regularAt_of_unique (y := g t) hm.1 (by rwa [hπ]) ?_⟩
  rw [hπ]
  exact ⟨e t i, rfl, fun _ h => hi h⟩

theorem dim_eq_of_regularAt (hy : y ∈ S ∩ L.V) (hu : π y ∈ L.U) (hr : RegularAt S y d) : d = k := by
  obtain ⟨z, ⟨hz, hk⟩, hd⟩ := ((L.frequently_regularAt hy hu).and_eventually hr.eventually_regularAt).exists
  exact (hd hz).dim_eq hk

end Coordinates.ExtendedSheets
end ZilberPink
