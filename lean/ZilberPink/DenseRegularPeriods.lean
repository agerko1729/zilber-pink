import ZilberPink.SubvarietyPeriodRegular
import ZilberPink.HodgeImageDimension

/-!
# Density of regular classes in the period image

On a smooth compact base, every irreducible closed subvariety
has dense regular periods of dimension its maximal flag rank.
-/

namespace ZilberPink.Coordinates.Variation

open Set PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral)
  (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
  (hs : M.Smooth) (hc : M.ClassicallyCompact) (Y : Subvariety X)

include hQ hI hs hc

theorem dense_regular_polarizedPeriodImage :
    V.polarizedPeriodImage hΓ Y ⊆ closure {p ∈ V.polarizedPeriodImage hΓ Y |
      RegularQuotient (closure (V.polarizedPeriodImage hΓ Y)) p (V.data.p Y).toNat} := by
  letI := t2Space (w := V.weight) (a := V.label) Γ hQ hI
  letI := isCompact_iff_compactSpace.mp (V.isCompact_polarizedPeriodImage hΓ hs hc Y)
  intro p hp
  obtain ⟨C, rfl⟩ := Quotient.exists_rep p
  refine mem_closure_iff.mpr fun W ho hm => ?_
  have hw : IsOpen (PolarizedQuotient.mk Γ ⁻¹' W) := ho.preimage (isOpenQuotientMap Γ hQ).continuous
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp hw
  have he' (D : polarizedFrames V.weight V.label (V.Q z)) :
      D.val ∈ U ↔ PolarizedQuotient.mk Γ D ∈ W := Set.ext_iff.mp he D
  obtain ⟨D, hD, hd, _, k, _, h⟩ := V.exists_regular_subvariety_period hΓ hQ hI hU
    ⟨C, (he' C).mpr hm, hp⟩
  have hr : RegularQuotient (closure (V.polarizedPeriodImage hΓ Y)) (PolarizedQuotient.mk Γ D) k := by
    rwa [(V.isClosed_polarizedPeriodImage hΓ hs hc hQ hI Y).closure_eq]
  rw [V.compact_regular_periodImage_dimension hΓ hQ hI hs hc hr] at hr
  exact ⟨_, (he' D).mp hD, hd, hr⟩

include hN in
theorem dense_regular_hodgePeriodImage :
    V.domainPeriodImage hΓ (V.hodgeDomain z) Y ⊆ closure {p ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y |
      DomainQuotient.Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p (V.data.p Y).toNat} := by
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) Y
  let R := {p ∈ A | DomainQuotient.Regular (closure A) p (V.data.p Y).toNat}
  have he : Subtype.val '' A = V.polarizedPeriodImage hΓ Y :=
    V.domainPeriodImage_val hΓ _ (V.period_mem_hodgeDomain hΓ hs) Y
  have hsub : {p ∈ V.polarizedPeriodImage hΓ Y |
      RegularQuotient (closure (V.polarizedPeriodImage hΓ Y)) p (V.data.p Y).toNat} ⊆ Subtype.val '' R := by
    rintro p ⟨hp, hr⟩
    obtain ⟨q, hq, rfl⟩ := he.symm ▸ hp
    exact ⟨q, ⟨hq, (V.regular_hodgePeriodImage_iff hΓ hQ hN hs).mpr hr⟩, rfl⟩
  change A ⊆ closure R
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image R, ← image_subset_iff, he]
  exact (V.dense_regular_polarizedPeriodImage hΓ hQ hI hs hc Y).trans (closure_mono hsub)

end ZilberPink.Coordinates.Variation
