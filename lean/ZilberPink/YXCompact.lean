import ZilberPink.YHChart

/-!
# Continuity and local integrability of the invariant density
-/

namespace ZilberPink.Energy.Hermitian.FlatMetric

open Filter MeasureTheory Set
open scoped Topology

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} (M : FlatMetric X ρ)

theorem density_local (p : Ω) :
    M.baseDensity =ᶠ[𝓝 (X.z p)] density (M.localForm p) := by
  have hm : ∀ᶠ q in 𝓝 p, M.value =ᶠ[𝓝 q] M.localForm p ∘ X.z :=
    eventually_eventually_nhds.mpr (M.agrees p)
  filter_upwards [X.open_z.image_mem_nhds hm] with z hz
  obtain ⟨q, hq, rfl⟩ := hz
  rw [M.baseDensity_eq]
  apply density_congr
  filter_upwards [X.open_z.image_mem_nhds ((M.agrees q).symm.trans hq)] with t ht
  obtain ⟨_, hh, rfl⟩ := ht
  exact hh

theorem continuousOn_density : ContinuousOn M.baseDensity X.base := by
  intro z hz
  obtain ⟨p, hp⟩ := X.onto ⟨z, hz⟩
  have he : X.z p = z := congrArg Subtype.val hp
  rw [← he]
  exact ((density_continuous (M.local_pos p) (M.smooth p)).congr_of_eventuallyEq
    (M.density_local p)).continuousWithinAt

theorem integrableOn {U : Set ℂ} (hc : IsCompact U) (hs : U ⊆ X.base) :
    IntegrableOn M.baseDensity U :=
  (M.continuousOn_density.mono hs).integrableOn_compact hc

end ZilberPink.Energy.Hermitian.FlatMetric
