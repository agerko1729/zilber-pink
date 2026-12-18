import ZilberPink.DomainPeriodImage
import ZilberPink.GenericRegion
import ZilberPink.HodgeDomain

/-!
# The generic Mumford–Tate domain and the ambient period quotient

The reference frame can be special. The group is the generic
group in that marking. Under normalization, the domain classes
form a closed region, and restricting the frames to the real
domain preserves the relative singularity test on the closure.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {z : X}
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- The relative holomorphic test on the closure inside the
real domain of the generic group. -/
def hodgeSingular : Set (FlagQuotient V.label Γ) :=
  V.domainSingular hΓ (V.hodgeDomain z)

theorem period_mem_hodgeDomain (hs : M.Smooth) (x : M.Points) :
    V.polarizedPeriodMap hΓ x ∈ PolarizedQuotient.mk Γ '' V.hodgeDomain z := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point (M.value x)) (M.point z)
  exact ⟨_, V.transportedFrame_mem_hodgeDomain hs γ, rfl⟩

/-- The actual period map into the restricted quotient. -/
noncomputable def hodgePeriodMap (hs : M.Smooth) : M.Points → DomainQuotient Γ (V.hodgeDomain z) :=
  V.domainPeriodMap hΓ (V.hodgeDomain z) (V.period_mem_hodgeDomain hΓ hs)

theorem continuous_hodgePeriodMap (hs : M.Smooth) : Continuous (V.hodgePeriodMap hΓ hs) :=
  V.continuous_domainPeriodMap hΓ _ _ hs

theorem hodgePeriodImage_eq (hs : M.Smooth) (Y : Subvariety X) :
    V.domainPeriodImage hΓ (V.hodgeDomain z) Y = V.hodgePeriodMap hΓ hs '' (M.value ⁻¹' (Y : Set X)) :=
  V.domainPeriodImage_eq_image hΓ _ _ Y

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
include hQ hN

theorem hodgeDomain_locallySaturated (hs : M.Smooth) :
    DomainQuotient.LocallySaturated Γ (V.hodgeDomain z) :=
  fun _ hx => PolarizedQuotient.eventually_mem_genericDomain (V.rational_genericGroup hs z)
    (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z) hQ hN hx

theorem isClosed_hodgeDomain_region (hs : M.Smooth) :
    IsClosed (PolarizedQuotient.mk Γ '' V.hodgeDomain z) :=
  PolarizedQuotient.isClosed_image_genericDomain (V.rational_genericGroup hs z)
    (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z) hQ hN

theorem isOpenQuotientMap_hodgeDomain (hs : M.Smooth) :
    IsOpenQuotientMap (DomainQuotient.project (Γ := Γ) (D := V.hodgeDomain z)) :=
  DomainQuotient.isOpenQuotientMap hQ (V.hodgeDomain_locallySaturated hQ hN hs)

/-- The entire closures have identical singular classes. Neither
torsion-freeness nor compactness of the source is required. -/
theorem hodgeSingular_eq (hs : M.Smooth) :
    V.hodgeSingular hΓ = V.periodSingular hΓ :=
  V.domainSingular_eq hΓ (V.hodgeDomain z) (V.period_mem_hodgeDomain hΓ hs) hQ
    (V.hodgeDomain_locallySaturated hQ hN hs) (V.isClosed_hodgeDomain_region hQ hN hs)

end ZilberPink.Coordinates.Variation
