import ZilberPink.CompactDomainGerms
import ZilberPink.OpenRegularPeriod

/-!
# Classical closedness of the singular test

The relative singular set of any closed subset of a generic
domain quotient is closed in the classical topology. This
alone gives no Zariski closedness on a quasi-projective base.
-/

namespace ZilberPink.Coordinates.Variation

open DomainQuotient Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} {A : Set (DomainQuotient Γ (V.hodgeDomain z))}
    {x : DomainQuotient Γ (V.hodgeDomain z)} {k : ℕ}
include hs

theorem eventually_regular_hodge
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (ha : IsClosed A) (hr : Regular A x k) :
    ∀ᶠ y in 𝓝 x, y ∈ A → Regular A y k := by
  letI := V.locallyCompactSpace_hodge hs hQ hN
  have hd := V.hodgeDomain_locallySaturated hQ hN hs
  have h := PolarizedQuotient.eventually_regularQuotient hQ hI (compactGerm_region ha x)
    ((regular_iff x hQ hd A k).mp hr)
  filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with y hy hm
  exact (regular_iff y hQ hd A k).mpr (hy ⟨y, hm, rfl⟩)

variable (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
include hΓ hl

theorem eventually_regular_domain (ha : IsClosed A) (hr : Regular A x k) :
    ∀ᶠ y in 𝓝 x, y ∈ A → Regular A y k := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let E := P.identification.homeo
  have he (y) : Regular A y k ↔ Regular (E '' A) (E y) k := P.acts.regular_iff rfl rfl
  have h := (P.lattice.variation hs).eventually_regular_hodge hs P.isometry P.integral P.normalizes
    (E.isClosedMap A ha) ((he x).mp hr)
  filter_upwards [(E.continuous.tendsto x).eventually h] with y hy hm
  exact (he y).mpr (hy ⟨y, hm, rfl⟩)

theorem isClosed_domain_singular (ha : IsClosed A) :
    IsClosed {y ∈ A | ¬ ∃ k, Regular A y k} := by
  apply isClosed_of_closure_subset
  intro y hy
  refine ⟨closure_minimal (fun _ h => h.1) ha hy, ?_⟩
  rintro ⟨k, hk⟩
  obtain ⟨u, hu, hr⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
    (V.eventually_regular_domain hs hΓ hl ha hk)).exists
  exact hu.2 ⟨k, hr hu.1⟩

theorem isClosed_domainSingular_preimage_classical :
    IsClosed (M.value ⁻¹' (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ)) := by
  let A := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))
  have he : M.value ⁻¹' (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) =
      V.hodgePeriodMap hΓ hs ⁻¹' {y ∈ A | ¬ ∃ k, Regular A y k} := by
    ext y
    have hm : V.hodgePeriodMap hΓ hs y ∈ A := by
      unfold A
      rw [V.hodgePeriodImage_eq hΓ hs]
      exact subset_closure ⟨y, mem_univ _, rfl⟩
    change V.chosenPeriodMap hΓ (M.value y) ∈ V.hodgeSingular hΓ ↔
      V.hodgePeriodMap hΓ hs y ∈ A ∧ _
    rw [V.mem_hodgeSingular_iff hΓ hs, M.point_value, and_iff_right hm]
  rw [he]
  exact (V.isClosed_domain_singular hs hΓ hl isClosed_closure).preimage (V.continuous_hodgePeriodMap hΓ hs)

end ZilberPink.Coordinates.Variation
