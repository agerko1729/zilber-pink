import ZilberPink.AAQBase

/-!
# Arithmetic base samples in a compact input
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem StableOverAlgebraics.exists_samples_in_compact (hM : M.StableOverAlgebraics)
    {A : Set X} (hA : IsCompact (M.value ⁻¹' A)) {I : Ultrafilter ℕ} {u : ℕ → ℕ}
    {Z : ℕ → Subvariety X} (hu : Tendsto u (I : Filter ℕ) atTop)
    (hz : ∀ᶠ a in (I : Filter ℕ), Z a ∈ M.chartBounded (u a))
    (ha : ∀ᶠ a in (I : Filter ℕ), (Z a : Set X) ⊆ A) :
    ∃ (c : ℕ) (b : ℕ → X) (x : X), x ∈ A ∧ Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)) ∧
      ∀ j, M.rep x j ≠ 0 → M.BaseSamples I u c j Z b := by
  obtain ⟨c,hc⟩ := hM.exists_base_samples
  obtain ⟨b,hb,hs⟩ := hc I u Z hu hz
  have he : M.value ⁻¹' A ∈ I.map (M.point ∘ b) :=
    (ha.and hb).mono fun a h => h.1 h.2.1
  obtain ⟨x,hx,ht⟩ := hA.ultrafilter_le_nhds (I.map (M.point ∘ b)) (le_principal_iff.mpr he)
  refine ⟨c,b,M.value x,hx,ht,fun j hj => hs j ?_⟩
  have hh : M.Near (M.value x) (fun y => M.rep y j ≠ 0) :=
    ⟨j,hj,univ,univ_mem,fun _ h _ => h⟩
  exact hh.eventually_of_tendsto ht

end ZilberPink.Coordinates.ProjectiveModel
