import ZilberPink.ComplexGerms

/-!
# A finite family of tests determining a constructible germ

Enumerate the allowed patterns of vanishing of finitely many
functions on a common neighborhood.
-/

namespace ZilberPink.ComplexGerms

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {S : Set E}

/-- The membership test depends only on which functions vanish. -/
theorem ConstructibleAt.exists_tests (h : ConstructibleAt S x) :
    ∃ F : Finset (E → ℂ), (∀ f ∈ F, AnalyticAt ℂ f x) ∧
      ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, (∀ f ∈ F, f y = 0 ↔ f z = 0) → (y ∈ S ↔ z ∈ S) := by
  classical
  induction h with
  | @zero f x hf =>
      exact ⟨{f}, by simpa, Set.univ, univ_mem, fun y _ z _ h => h f (by simp)⟩
  | union _ _ hs ht =>
      obtain ⟨F, ha, U, hu, hp⟩ := hs
      obtain ⟨G, hb, V, hv, hq⟩ := ht
      refine ⟨F ∪ G, fun f h => (Finset.mem_union.mp h).elim (ha f) (hb f),
        U ∩ V, inter_mem hu hv, fun y hy z hz h => ?_⟩
      exact or_congr (hp y hy.1 z hz.1 (fun f hf => h f (Finset.mem_union_left G hf)))
        (hq y hy.2 z hz.2 (fun f hf => h f (Finset.mem_union_right F hf)))
  | compl _ ih =>
      obtain ⟨F, ha, U, hu, hp⟩ := ih
      exact ⟨F, ha, U, hu, fun y hy z hz h => (hp y hy z hz h).not⟩
  | congr _ he ih =>
      obtain ⟨F, ha, U, hu, hp⟩ := ih
      exact ⟨F, ha, U ∩ _, inter_mem hu he, fun y hy z hz h =>
        hy.2.symm.trans ((hp y hy.1 z hz.1 h).trans hz.2)⟩

/-- Some collection of the finitely many vanishing patterns
describes the germ. -/
theorem ConstructibleAt.exists_patterns (h : ConstructibleAt S x) :
    ∃ F : Finset (E → ℂ), (∀ f ∈ F, AnalyticAt ℂ f x) ∧
      ∃ D : Finset (Finset (E → ℂ)), (∀ G ∈ D, G ⊆ F) ∧
        ∀ᶠ y in 𝓝 x, y ∈ S ↔ ∃ G ∈ D, ∀ f ∈ F, f y = 0 ↔ f ∈ G := by
  classical
  obtain ⟨F, ha, U, hu, hk⟩ := h.exists_tests
  let D := F.powerset.filter (fun G => ∃ y ∈ U, y ∈ S ∧ ∀ f ∈ F, f y = 0 ↔ f ∈ G)
  refine ⟨F, ha, D, fun _ hg => Finset.mem_powerset.mp (Finset.mem_filter.mp hg).1, ?_⟩
  filter_upwards [hu] with y hy
  constructor
  · intro hys
    let G := F.filter (fun f => f y = 0)
    have he : ∀ f ∈ F, f y = 0 ↔ f ∈ G := by intro f hf; simp [G, hf]
    exact ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      y, hy, hys, he⟩, he⟩
  · rintro ⟨G, hg, he⟩
    obtain ⟨z, hz, hzs, he'⟩ := (Finset.mem_filter.mp hg).2
    exact (hk y hy z hz (fun f hf => (he f hf).trans (he' f hf).symm)).mpr hzs

end ZilberPink.ComplexGerms
