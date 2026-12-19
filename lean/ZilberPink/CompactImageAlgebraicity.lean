import ZilberPink.DomainPullback
import ZilberPink.ProperImageGerms
import ZilberPink.ClosedDomainSingular

/-!
# Singular classes of the compact period image

For a smooth compact base, the period image and its singular
set have local equations in the original quotient. Pulling
back the singular equations and applying Chow proves Zariski
closedness on the base.
-/

namespace ZilberPink.Coordinates

open Set ComplexGerms DomainQuotient

variable {r k : ℕ}

namespace DomainQuotient

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {x : DomainQuotient Γ D}

theorem EmbeddingChart.image_irregular (L : EmbeddingChart x k) (A : Set (DomainQuotient Γ D)) :
    L.coord '' ({y ∈ A | ¬ ∃ l, Regular A y l} ∩ L.region) =
      {v ∈ L.coord '' (A ∩ L.region) | ¬ ∃ l, RegularAt (L.coord '' (A ∩ L.region)) v l} := by
  ext v
  constructor
  · rintro ⟨y, ⟨⟨hy, hn⟩, hu⟩, rfl⟩
    exact ⟨⟨y, ⟨hy, hu⟩, rfl⟩, (not_congr (exists_congr (L.regular_iff hu hy))).mp hn⟩
  · rintro ⟨⟨y, ⟨hy, hu⟩, rfl⟩, hn⟩
    exact ⟨y, ⟨⟨hy, (not_congr (exists_congr (L.regular_iff hu hy))).mpr hn⟩, hu⟩, rfl⟩

end DomainQuotient

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) (hk : M.ClassicallyCompact)

include hs hl hk

theorem analytic_domainPeriodImage_compact :
    AnalyticSubset (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) := by
  refine ⟨V.isClosed_domainPeriodImage_compact hs hΓ hl hk (whole X), fun C hC _ L => ?_⟩
  obtain ⟨m, ⟨B⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (project C)
  obtain ⟨P⟩ := V.compact_embedded_periodImage hs hΓ hl hk B hC
  exact (V.embeddingChart_zerosAt_iff hs hΓ hl B L B.mem _).mp (P.zerosAt ⟨_, ⟨hC, B.mem⟩, rfl⟩)

theorem analytic_domainSingular_compact :
    let A := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))
    AnalyticSubset {y ∈ A | ¬ ∃ k, Regular A y k} := by
  have hc := V.isClosed_domainPeriodImage_compact hs hΓ hl hk (whole X)
  rw [hc.closure_eq]
  let A := V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)
  refine ⟨V.isClosed_domain_singular hs hΓ hl hc, fun C hC _ L => ?_⟩
  obtain ⟨m, ⟨B⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (project C)
  obtain ⟨P⟩ := V.compact_embedded_periodImage hs hΓ hl hk B hC.1
  apply (V.embeddingChart_zerosAt_iff hs hΓ hl B L B.mem _).mp
  change ZerosAt (B.coord '' ({y ∈ A | ¬ ∃ k, Regular A y k} ∩ B.region)) _
  rw [B.image_irregular]
  exact P.singular_any_zerosAt ⟨_, ⟨hC.1, B.mem⟩, rfl⟩

omit hl hk in
theorem domainSingular_preimage_eq :
    let A := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))
    V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ =
      (V.hodgePeriodMap hΓ hs ∘ M.point) ⁻¹' {y ∈ A | ¬ ∃ k, Regular A y k} := by
  let A := closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))
  ext y
  have hm : V.hodgePeriodMap hΓ hs (M.point y) ∈ A := by
    unfold A
    rw [V.hodgePeriodImage_eq hΓ hs]
    exact subset_closure ⟨_, mem_univ _, rfl⟩
  change V.chosenPeriodMap hΓ y ∈ V.hodgeSingular hΓ ↔ V.hodgePeriodMap hΓ hs (M.point y) ∈ A ∧ _
  rw [V.mem_hodgeSingular_iff hΓ hs, and_iff_right hm]
  rfl

theorem analytic_domainSingular_preimage_compact :
    M.PlotAnalyticSet (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  rw [V.domainSingular_preimage_eq hs hΓ]
  exact V.analytic_domain_preimage hs hΓ hl (V.analytic_domainSingular_compact hs hΓ hl hk)

theorem isClosed_domainSingular_preimage_compact :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) :=
  ProjectiveModel.PlotAnalyticSet.isClosed_of_projective
    (V.analytic_domainSingular_preimage_compact hs hΓ hl hk) hk.projective hs.2

end Variation
end ZilberPink.Coordinates
