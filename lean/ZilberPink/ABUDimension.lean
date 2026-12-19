import ZilberPink.ABUPresentation

/-!
# Regular dimension of closed period images

For any irreducible subvariety, including singular ones,
closedness of its attained period image suffices for density
and unique dimension of its regular classes. Properness of
the period map gives this closedness on all subvarieties.
-/

namespace ZilberPink.Coordinates.Variation

open Set PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral)
  (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
  (hs : M.Smooth) (Y : Subvariety X)

include hQ hI hs

private theorem dense_regular_polarizedPeriodImage_of_closed
    [BaireSpace (V.polarizedPeriodImage hΓ Y)] (hc : IsClosed (V.polarizedPeriodImage hΓ Y)) :
    V.polarizedPeriodImage hΓ Y ⊆ closure {p ∈ V.polarizedPeriodImage hΓ Y |
      RegularQuotient (closure (V.polarizedPeriodImage hΓ Y)) p (V.data.p Y).toNat} := by
  letI := t2Space (w := V.weight) (a := V.label) Γ hQ hI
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
    rwa [hc.closure_eq]
  rw [V.regular_periodImage_dimension hΓ hQ hI hs hr (Filter.Eventually.of_forall fun _ hz => hc.closure_subset hz)] at hr
  exact ⟨_, (he' D).mp hD, hd, hr⟩

include hN in
private theorem dense_regular_hodgePeriodImage_of_closed
    (hc : IsClosed (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) :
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
  letI := t2Space (w := V.weight) (a := V.label) Γ hQ hI
  letI := V.locallyCompactSpace_hodge hs hQ hN
  letI : LocallyCompactSpace A := hc.locallyCompactSpace
  letI : BaireSpace (V.polarizedPeriodImage hΓ Y) := by
    rw [← he]
    exact (Topology.IsEmbedding.subtypeVal.homeomorphImage A).baireSpace
  have hc' : IsClosed (V.polarizedPeriodImage hΓ Y) := by
    rw [← he]
    exact (V.isClosed_hodgeDomain_region hQ hN hs).isClosedMap_subtype_val _ hc
  exact (V.dense_regular_polarizedPeriodImage_of_closed hΓ hQ hI hs Y hc').trans (closure_mono hsub)

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation

open Set DomainQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

theorem isClosed_domainPeriodImage_of_proper (hp : IsProperMap (V.hodgePeriodMap hΓ hs))
    (Y : Subvariety X) : IsClosed (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) := by
  rw [V.hodgePeriodImage_eq hΓ hs]
  exact hp.isClosedMap _ (Y.isClosed.preimage M.continuous_value)

include hl

theorem dense_regular_domainPeriodImage_of_closed (Y : Subvariety X)
    (hc : IsClosed (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) :
    V.domainPeriodImage hΓ (V.hodgeDomain z) Y ⊆ closure {p ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y |
      Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p (V.data.p Y).toNat} := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let E := P.identification.homeo
  let W := P.lattice.variation hs
  let hΓ' := P.lattice.monodromyGroup_le hs hΓ
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) Y
  let B := W.domainPeriodImage hΓ' (W.hodgeDomain z) Y
  let R := {p ∈ A | Regular (closure A) p (V.data.p Y).toNat}
  have he : E '' A = B := P.periodImage_eq hΓ Y
  have hsub : {p ∈ B | Regular (closure B) p (W.data.p Y).toNat} ⊆ E '' R := by
    rintro p ⟨hp, hr⟩
    obtain ⟨q, hq, rfl⟩ := he.symm ▸ hp
    rw [P.lattice.data_eq hs] at hr
    exact ⟨q, ⟨hq, (P.regular_image_iff hΓ Y q _).mpr hr⟩, rfl⟩
  change A ⊆ closure R
  rw [E.isInducing.closure_eq_preimage_closure_image R, ← image_subset_iff, he]
  have hb : IsClosed B := he ▸ E.isClosedMap _ hc
  exact (W.dense_regular_hodgePeriodImage_of_closed hΓ' P.isometry P.integral P.normalizes hs Y hb).trans
    (closure_mono hsub)

end ZilberPink.Coordinates.Variation
