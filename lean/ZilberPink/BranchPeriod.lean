import ZilberPink.BranchMap
import ZilberPink.CompactEmbeddedPeriods

/-! # Dense local rank of period branches in integral quotient charts -/

namespace ZilberPink.Coordinates.Variation

open Filter Set DomainQuotient
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r k p : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral)
    {D : Set (polarizedFrames V.weight V.label (V.Q z))} (hD : LocallySaturated Γ D)
    (hm : ∀ t : M.Points, V.polarizedPeriodMap hΓ t ∈ PolarizedQuotient.mk Γ '' D)
    (hp : p = (V.data.p (whole X)).toNat)

def domainBranch [LocallyCompactSpace (DomainQuotient Γ D)] : BranchMap M Γ D p where
  map := V.domainPeriodMap hΓ D hm
  continuous := V.continuous_domainPeriodMap hΓ D hm hs
  charts := exists_embeddingChart hQ hI hD
  analytic L _ hx := V.germAnalytic_of_quotientHolomorphic hs hΓ hQ hI hD hm (L.holomorphic _ hx)
  full L x hx _ A := by
    let b := V.domainPeriodMap hΓ D hm
    let F := L.coord ∘ b ∘ M.point
    have ho (u : X) (hu : b (M.point u) ∈ L.region) : M.Near u (fun t => b (M.point t) ∈ L.region) :=
      (M.eventually_point_iff u (fun t => b t ∈ L.region)).mp
        ((V.continuous_domainPeriodMap hΓ D hm hs).continuousAt.eventually (L.isOpen.mem_nhds hu))
    have hn (u : X) (hu : b (M.point u) ∈ L.region) :
        M.GermAnalytic F u ∧ M.Near u (fun t => F t = F u ↔ t ∈ V.flagFiber u u) := by
      refine ⟨V.germAnalytic_of_quotientHolomorphic hs hΓ hQ hI hD hm (L.holomorphic _ hu),?_⟩
      refine ((ho u hu).and (V.near_polarizedPeriod_eq_iff hΓ hQ hI hs (V.covers u))).mono fun t ht => ?_
      have he : F t = F u ↔ b (M.point t) = b (M.point u) := ⟨L.injective ht.1 hu,congrArg L.coord⟩
      exact he.trans (Subtype.ext_iff.trans ht.2)
    obtain ⟨hh,hh'⟩ := V.rank_separating_period_coordinates hs A ((ho x hx).mono hn)
    exact (hh'.and_eventually hh).mono fun _ h => (le_antisymm h.2 h.1).trans hp.symm

end
end ZilberPink.Coordinates.Variation
