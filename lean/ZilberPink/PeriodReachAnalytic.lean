import ZilberPink.PeriodReachPresentation
import ZilberPink.ABUAnalytic

/-!
# Analytic closure and analytic singularities for arbitrary smooth bases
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

theorem analyticPeriodClosure : V.AnalyticPeriodClosure hΓ := by
  let A := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))
  have hc : IsClosed A := isClosed_closure
  constructor
  · refine ⟨hc, fun C hC _ L => ?_⟩
    obtain ⟨m, ⟨B⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (project C)
    obtain ⟨P⟩ := V.embedded_periodClosure hs hΓ hl B
    exact (V.embeddingChart_zerosAt_iff hs hΓ hl B L B.mem _).mp (P.zerosAt ⟨_, ⟨hC, B.mem⟩, rfl⟩)
  · refine ⟨V.isClosed_domain_singular hs hΓ hl hc, fun C hC _ L => ?_⟩
    obtain ⟨m, ⟨B⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (project C)
    obtain ⟨P⟩ := V.embedded_periodClosure hs hΓ hl B
    apply (V.embeddingChart_zerosAt_iff hs hΓ hl B L B.mem _).mp
    change ZerosAt (B.coord '' ({y ∈ A | ¬ ∃ k, Regular A y k} ∩ B.region)) _
    rw [B.image_irregular]
    exact P.singular_any_zerosAt ⟨_, ⟨hC.1, B.mem⟩, rfl⟩

theorem singular_preimage_proper : V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ≠ univ :=
  V.domainSingular_preimage_ne_univ_of_analytic hs hΓ hl (V.analyticPeriodClosure hs hΓ hl).1
end
end ZilberPink.Coordinates.Variation
