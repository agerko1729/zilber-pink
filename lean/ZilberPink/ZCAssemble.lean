import ZilberPink.ZCIntegral

/-!
# Patching a finite disjoint set of ends

The complement of their smaller neighborhoods must
be contained in a compact subset of the base.
-/

namespace ZilberPink.Energy.Hermitian

open Set MeasureTheory

variable {F Ω I : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U W : I → Set ℂ}

theorem patch_all (M : FlatMetric X ρ) (s : Finset I)
    (hp : ∀ i ∈ s, Patchable X ρ (U i) (W i)) (hd : (s : Set I).PairwiseDisjoint U) :
    ∃ N : FlatMetric X ρ, ∀ i ∈ s, IntegrableOn N.baseDensity (X.base \ W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨M, by simp⟩
  | @insert i s hi ih =>
    have hk : ∀ j ∈ s, Patchable X ρ (U j) (W j) := fun j hj => hp _ (Finset.mem_insert_of_mem hj)
    obtain ⟨L, hL⟩ := ih hk (fun j hj k hk' h => hd (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk') h)
    obtain ⟨N, hN, hI⟩ := (hp i (Finset.mem_insert_self ..)).2.2 L
    refine ⟨N, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hI
    have he : Disjoint (U j) (U i) := hd hj (Finset.mem_insert_self ..) (fun he => hi (he ▸ hj'))
    have hw := hk j hj'
    refine (hL j hj').congr_fun ?_ (X.open_base.measurableSet.diff hw.1.measurableSet)
    intro z hz
    exact hN ⟨hz.1, Set.disjoint_left.mp he ((hw.2.1 hz.1).resolve_right hz.2)⟩

theorem patch_integrable (M : FlatMetric X ρ) (s : Finset I)
    (hp : ∀ i ∈ s, Patchable X ρ (U i) (W i)) (hd : (s : Set I).PairwiseDisjoint U)
    {K : Set ℂ} (hc : IsCompact K) (hu : K ⊆ X.base)
    (he : ∀ z ∈ X.base, (∀ i ∈ s, z ∈ W i) → z ∈ K) :
    ∃ N : FlatMetric X ρ, IntegrableOn N.baseDensity X.base := by
  obtain ⟨N, hN⟩ := patch_all M s hp hd
  have hb : IntegrableOn N.baseDensity (⋃ i ∈ s, X.base \ W i) := integrableOn_finset_iUnion.mpr hN
  refine ⟨N, ((N.integrableOn hc hu).union hb).mono_set ?_⟩
  intro z hz
  by_cases hh : ∀ i ∈ s, z ∈ W i
  · exact .inl (he z hz hh)
  push Not at hh
  obtain ⟨i, hi, hn⟩ := hh
  exact .inr (mem_iUnion₂.mpr ⟨i, hi, hz, hn⟩)

end ZilberPink.Energy.Hermitian
