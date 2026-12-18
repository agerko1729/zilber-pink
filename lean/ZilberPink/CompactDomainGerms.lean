import ZilberPink.DomainCoordinates
import ZilberPink.LocalCompactInverse

/-!
# Compact neighborhoods in the generic domain quotient

An unquotiented holomorphic flag parameter covers a whole
quotient neighborhood. Images of small closed parameter
balls give compact neighborhoods even at ramified points.
-/

namespace ZilberPink.Coordinates

open Filter Set DomainQuotient
open scoped Topology Matrix.Norms.Elementwise

namespace DomainQuotient

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}

theorem Parameter.compact_nhds {C : D} (L : Parameter C k)
    (hp : Continuous (project (Γ := Γ) (D := D)))
    (hl : ∀ U ∈ 𝓝 (0 : Vec k), L.toQuotient Γ '' U ∈ 𝓝 (project (Γ := Γ) C))
    {U : Set (DomainQuotient Γ D)} (hU : U ∈ 𝓝 (project C)) :
    ∃ K ∈ 𝓝 (project C), K ⊆ U ∧ IsCompact K := by
  have ht : Tendsto (L.toQuotient Γ) (𝓝 0) (𝓝 (project C)) := by
    rw [← congrArg (project (Γ := Γ)) L.center]
    exact (hp.tendsto _).comp L.continuousAt_lift
  have hc : ∀ᶠ t in 𝓝 0, ContinuousAt (L.toQuotient Γ) t := by
    filter_upwards [L.analytic.eventually_analyticAt] with t ht
    exact (hp.tendsto _).comp (tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr ht.continuousAt))
  obtain ⟨K, hk, he, hK⟩ := LocallyCompactSpace.local_compact_nhds (0 : Vec k) _ (inter_mem (ht hU) hc)
  refine ⟨_, hl K hk, image_subset_iff.mpr (fun _ hx => (he hx).1), ?_⟩
  exact hK.image_of_continuousOn (fun _ hx => (he hx).2.continuousWithinAt)

theorem compactGerm_region [LocallyCompactSpace (DomainQuotient Γ D)]
    {A : Set (DomainQuotient Γ D)} (ha : IsClosed A) (x : DomainQuotient Γ D) :
    CompactGerm (Subtype.val '' A) x.val := by
  intro U hU
  obtain ⟨K, hk, he, hK⟩ := LocallyCompactSpace.local_compact_nhds x _ (continuous_subtype_val.continuousAt hU)
  refine ⟨Subtype.val '' (K ∩ A), ?_, (hK.inter_right ha).image continuous_subtype_val, ?_⟩
  · rintro _ ⟨y, ⟨hy, hm⟩, rfl⟩
    exact ⟨he hy, y, hm, rfl⟩
  · rw [nhds_subtype] at hk
    obtain ⟨W, hW, hw⟩ := mem_comap.mp hk
    filter_upwards [mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with y hy ha
    obtain ⟨z, hz, rfl⟩ := ha
    exact ⟨z, ⟨hw hy, hz⟩, rfl⟩

end DomainQuotient

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)}
include hs

theorem locallyCompactSpace_hodge
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z)) :
    LocallyCompactSpace (DomainQuotient Γ (V.hodgeDomain z)) := by
  constructor
  rintro x U hU
  obtain ⟨C, rfl⟩ := surjective_project x
  obtain ⟨L⟩ := V.exists_hodgeParameter hs C
  exact L.compact_nhds (V.isOpenQuotientMap_hodgeDomain hQ hN hs).continuous
    (fun _ h => L.covers hQ (V.hodgeDomain_locallySaturated hQ hN hs) h) hU

theorem locallyCompactSpace_domain (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) :
    LocallyCompactSpace (DomainQuotient Γ (V.hodgeDomain z)) := by
  constructor
  rintro x U hU
  obtain ⟨C, rfl⟩ := surjective_project x
  obtain ⟨L⟩ := V.exists_hodgeParameter hs C
  exact L.compact_nhds (V.isOpenQuotientMap_domain hs hΓ hl).continuous
    (fun _ h => V.domainParameter_covers hs hΓ hl L h) hU

end Variation
end ZilberPink.Coordinates
