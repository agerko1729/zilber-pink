import ZilberPink.DenseRegularPeriods
import ZilberPink.DomainCoordinates

/-!
# Regular image dimensions at rational level

On a smooth compact base the image of each irreducible closed
subvariety has dense attained regular classes. Their unique
dimension is the maximal flag rank on that subvariety. The
quotient retains the original group, including its stabilizers.

Without compactness the rank is a lower bound at every regular
class of the closure. Equality follows where the closure germ
is already attained.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  {V : Variation M r} {hs : M.Smooth} {z : X} {Γ : Subgroup (RationalChange r)}

namespace IntegralPresentation

variable (P : V.IntegralPresentation hs z Γ) (hΓ : V.monodromyGroup z ≤ Γ) (Y : Subvariety X)

theorem periodImage_eq :
    P.identification.homeo '' V.domainPeriodImage hΓ (V.hodgeDomain z) Y =
      (P.lattice.variation hs).domainPeriodImage (P.lattice.monodromyGroup_le hs hΓ)
        ((P.lattice.variation hs).hodgeDomain z) Y := by
  rw [V.hodgePeriodImage_eq hΓ hs, (P.lattice.variation hs).hodgePeriodImage_eq _ hs, image_image]
  simp only [P.periodMap_eq hΓ]

theorem regular_image_iff (p : DomainQuotient Γ (V.hodgeDomain z)) (k : ℕ) :
    Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p k ↔
      Regular (closure ((P.lattice.variation hs).domainPeriodImage (P.lattice.monodromyGroup_le hs hΓ)
        ((P.lattice.variation hs).hodgeDomain z) Y)) (P.identification.homeo p) k :=
  P.acts.regular_iff ((P.identification.homeo.image_closure _).trans (congrArg closure (P.periodImage_eq hΓ Y))) rfl

end IntegralPresentation

variable (V hs) (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
  {Y : Subvariety X} {p : DomainQuotient Γ (V.hodgeDomain z)} {k : ℕ}
include hs hl

theorem period_le_regular_domain_dimension
    (hr : Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p k) :
    V.data.p Y ≤ (k : ℤ) := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  rw [← P.lattice.data_eq hs]
  exact (P.lattice.variation hs).period_le_regular_hodge_dimension _ P.isometry P.integral P.normalizes hs
    ((P.regular_image_iff hΓ Y p k).mp hr)

theorem regular_domainPeriodImage_dimension
    (hr : Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p k)
    (ha : ∀ᶠ q in 𝓝 p, q ∈ closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) →
      q ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y) : k = (V.data.p Y).toNat := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  rw [← P.lattice.data_eq hs]
  apply (P.lattice.variation hs).regular_hodgePeriodImage_dimension _ P.isometry P.integral P.normalizes hs
    ((P.regular_image_iff hΓ Y p k).mp hr)
  let E := P.identification.homeo
  rw [← P.periodImage_eq hΓ Y, ← E.image_closure]
  have ht : Tendsto E.symm (𝓝 (E p)) (𝓝 p) := by
    simpa only [E.symm_apply_apply] using E.symm.continuous.tendsto (E p)
  filter_upwards [ht.eventually ha] with q hq hm
  obtain ⟨x, hx, rfl⟩ := hm
  rw [E.symm_apply_apply] at hq
  exact ⟨x, hq hx, rfl⟩

variable (hc : M.ClassicallyCompact)
include hc

theorem isClosed_domainPeriodImage_compact (Y : Subvariety X) :
    IsClosed (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) := by
  letI := V.t2Space_domain hs hΓ hl
  letI := M.compactSpace_points_iff.mpr hc
  rw [V.hodgePeriodImage_eq hΓ hs]
  exact ((Y.isClosed.preimage M.continuous_value).isCompact.image (V.continuous_hodgePeriodMap hΓ hs)).isClosed

theorem compact_regular_domainPeriodImage_dimension
    (hr : Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p k) :
    k = (V.data.p Y).toNat :=
  V.regular_domainPeriodImage_dimension hs hΓ hl hr
    (Eventually.of_forall fun _ h => (V.isClosed_domainPeriodImage_compact hs hΓ hl hc Y).closure_subset h)

theorem dense_regular_domainPeriodImage (Y : Subvariety X) :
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
  exact (W.dense_regular_hodgePeriodImage hΓ' P.isometry P.integral P.normalizes hs hc Y).trans (closure_mono hsub)

theorem exists_regular_domainPeriodImage_iff (Y : Subvariety X) (k : ℕ) :
    (∃ p ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y,
      Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p k) ↔ k = (V.data.p Y).toNat := by
  constructor
  · rintro ⟨_, _, hr⟩
    exact V.compact_regular_domainPeriodImage_dimension hs hΓ hl hc hr
  · rintro rfl
    obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
    have h : V.hodgePeriodMap hΓ hs (M.point x) ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y := by
      rw [V.hodgePeriodImage_eq hΓ hs]
      exact ⟨M.point x, hx, rfl⟩
    obtain ⟨p, _, hp⟩ := mem_closure_iff.mp (V.dense_regular_domainPeriodImage hs hΓ hl hc Y h)
      univ isOpen_univ (mem_univ _)
    exact ⟨p, hp⟩

end ZilberPink.Coordinates.Variation
