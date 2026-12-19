import ZilberPink.PeriodReachAnalytic

/-!
# Dimension of the regular germs of the period-image closure
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ArcResolution DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

theorem periodClosure_dimension (hb : b ∈ closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)))
    (h : Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))) b k) :
    k = (V.data.p (whole X)).toNat := by
  obtain ⟨_,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl b
  obtain ⟨P⟩ := V.embedded_periodClosure hs hΓ hl L
  have hx : L.coord b ∈ L.coord '' (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) ∩ L.region) :=
    ⟨b,⟨hb,L.mem⟩,rfl⟩
  obtain ⟨_,⟨K⟩⟩ := P.has_sheets hx
  have hm := K.eventually_chart.self_of_nhds
  exact K.dim_eq_of_regularAt ⟨hx,hm.1⟩ hm.2 ((L.regular_iff L.mem hb k).mp h)

theorem irregular_iff_singular (t : X) :
    ¬ Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)))
      (V.hodgePeriodMap hΓ hs (M.point t)) (V.data.p (whole X)).toNat ↔
        V.chosenPeriodMap hΓ t ∈ V.hodgeSingular hΓ := by
  rw [V.mem_hodgeSingular_iff hΓ hs]
  have h : V.hodgePeriodMap hΓ hs (M.point t) ∈ closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) := by
    rw [V.domainPeriodImage_whole_eq_range hs hΓ]; exact subset_closure (mem_range_self _)
  exact not_congr ⟨fun hp => ⟨_,hp⟩,fun ⟨k,hk⟩ => (V.periodClosure_dimension hs hΓ hl h hk) ▸ hk⟩
end
end ZilberPink.Coordinates.Variation
