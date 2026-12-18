import ZilberPink.HodgeQuotient
import ZilberPink.RegularPeriodRanks

/-!
# Period dimension in the generic domain quotient

In the compact case, any regular class on the closure of
the image of an irreducible closed subvariety has dimension
equal to its maximal holomorphic flag rank. More generally
it suffices for the closure germ to consist of attained
period classes. No smoothness of the subvariety is required.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r k : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral)
  (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z)) (hs : M.Smooth)
  {Y : Subvariety X} {p : DomainQuotient Γ (V.hodgeDomain z)}

include hQ hN hs in
theorem regular_hodgePeriodImage_iff :
    Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p k ↔
      PolarizedQuotient.RegularQuotient (closure (V.polarizedPeriodImage hΓ Y)) p.val k := by
  rw [regular_closure_iff p hQ (V.hodgeDomain_locallySaturated hQ hN hs) _
    (V.isClosed_hodgeDomain_region hQ hN hs),
    V.domainPeriodImage_val hΓ _ (V.period_mem_hodgeDomain hΓ hs)]

include hQ hI hN hs

theorem period_le_regular_hodge_dimension
    (hr : Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p k) :
    V.data.p Y ≤ (k : ℤ) :=
  (V.regular_periodImage_ranks hΓ hQ hI hs ((V.regular_hodgePeriodImage_iff hΓ hQ hN hs).mp hr)).1

theorem regular_hodgePeriodImage_dimension
    (hr : Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p k)
    (ha : ∀ᶠ q in 𝓝 p, q ∈ closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) →
      q ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y) : k = (V.data.p Y).toNat := by
  apply V.regular_periodImage_dimension hΓ hQ hI hs ((V.regular_hodgePeriodImage_iff hΓ hQ hN hs).mp hr)
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) Y
  have hA : Subtype.val '' A = V.polarizedPeriodImage hΓ Y :=
    V.domainPeriodImage_val hΓ _ (V.period_mem_hodgeDomain hΓ hs) Y
  rw [nhds_subtype] at ha
  obtain ⟨U, hu, hh⟩ := mem_comap.mp ha
  rw [← hA, ← DomainQuotient.image_closure A (V.isClosed_hodgeDomain_region hQ hN hs)]
  filter_upwards [hu] with y hy hm
  obtain ⟨q, hq, rfl⟩ := hm
  exact ⟨q, hh (a := q) hy hq, rfl⟩

theorem compact_regular_hodgePeriodImage_dimension (hc : M.ClassicallyCompact)
    (hr : Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) p k) :
    k = (V.data.p Y).toNat :=
  V.compact_regular_periodImage_dimension hΓ hQ hI hs hc ((V.regular_hodgePeriodImage_iff hΓ hQ hN hs).mp hr)

end ZilberPink.Coordinates.Variation
