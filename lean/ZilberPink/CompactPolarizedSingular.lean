import ZilberPink.CompactEmbeddedPeriods
import ZilberPink.ProjectiveAnalytic
import ZilberPink.ProperImageGerms

/-!
# Singular preimages on compact smooth bases

Use a local holomorphic embedding of the frame quotient to
pull back equations for the singular set of a compactly presented
period image. In the full polarized quotient, the frames over the
attained image form a saturated set with compact quotient.
-/

namespace ZilberPink.Coordinates.Variation

open ComplexGerms DomainQuotient Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)}
  (hΓ : V.monodromyGroup z ≤ Γ)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral) (hs : M.Smooth) (hk : M.ClassicallyCompact)
include hQ hI hs hk

/-- The singular preimage on a locally saturated region containing
all period values has local holomorphic equations. -/
theorem analytic_domainSingular_plot_compact {D : Set (polarizedFrames V.weight V.label (V.Q z))}
    (hD : LocallySaturated Γ D) (hm : ∀ t : M.Points, V.polarizedPeriodMap hΓ t ∈ PolarizedQuotient.mk Γ '' D)
    [LocallyCompactSpace (DomainQuotient Γ D)] :
    M.PlotAnalyticSet (V.chosenPeriodMap hΓ ⁻¹' V.domainSingular hΓ D) := by
  let A := V.domainPeriodImage hΓ D (whole X)
  let P := V.domainPeriodMap hΓ D hm
  have hc : IsClosed A :=
    (V.isClosed_polarizedPeriodImage hΓ hs hk hQ hI (whole X)).preimage continuous_subtype_val
  have hP (y : M.Points) : P y ∈ A := by
    rw [show A = P '' univ from V.domainPeriodImage_eq_image hΓ D hm (whole X)]
    exact mem_image_of_mem P (mem_univ y)
  have he (y : X) : V.chosenPeriodMap hΓ y ∈ V.domainSingular hΓ D ↔
      ¬ ∃ k, Regular A (P (M.point y)) k := by
    have hh : PolarizedQuotient.forget Γ (P (M.point y)).val = V.chosenPeriodMap hΓ y :=
      V.forget_polarizedPeriodMap hΓ _
    rw [domainSingular, show closure (V.domainPeriodImage hΓ D (whole X)) = A from hc.closure_eq]
    constructor
    · rintro ⟨t, ⟨_, ht⟩, heq⟩
      have ht' : t = P (M.point y) := Subtype.ext (PolarizedQuotient.forget_injective Γ (heq.trans hh.symm))
      rwa [ht'] at ht
    · exact fun h => ⟨P (M.point y), ⟨hP _, h⟩, hh⟩
  intro d f hf
  let g := P ∘ M.point ∘ f
  obtain ⟨k, ⟨L⟩⟩ := exists_embeddingChart hQ hI hD (g 0)
  obtain ⟨B⟩ := V.compact_embedded_image hs hΓ hQ hI hD hm hk L (hP _)
  let S := L.coord '' (A ∩ L.region)
  have hz : ZerosAt {y ∈ S | ¬ ∃ j, RegularAt S y j} (L.coord (g 0)) :=
    B.singular_any_zerosAt ⟨g 0, ⟨hP _, L.mem⟩, rfl⟩
  have hg : AnalyticAt ℂ (L.coord ∘ g) 0 :=
    (V.germAnalytic_of_quotientHolomorphic hs hΓ hQ hI hD hm (L.holomorphic _ L.mem)).plot hf
  have ht : ContinuousAt g 0 := (V.continuous_domainPeriodMap hΓ D hm hs).continuousAt.comp hf.continuousAt_point
  change ZerosAt {t | V.chosenPeriodMap hΓ (f t) ∈ V.domainSingular hΓ D} 0
  apply (hz.preimage hg rfl).congr
  filter_upwards [ht.tendsto.eventually (L.isOpen.mem_nhds L.mem)] with t hL
  have hm : L.coord (g t) ∈ S := ⟨g t, ⟨hP _, hL⟩, rfl⟩
  have hr (j : ℕ) : Regular A (g t) j ↔ RegularAt S (L.coord (g t)) j :=
    L.regular_iff hL (hP _) j
  change (L.coord (g t) ∈ S ∧ ¬ ∃ j, RegularAt S (L.coord (g t)) j) ↔ _
  simp only [hm, true_and, ← hr, he]
  rfl

/-- Restrict to the compact quotient of the attained polarized
frames. This needs no normalization of the generic group. -/
theorem analytic_periodSingular_preimage_compact :
    M.PlotAnalyticSet (V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ) := by
  let A := V.polarizedPeriodImage hΓ (whole X)
  let D := PolarizedQuotient.mk Γ ⁻¹' A
  have he : PolarizedQuotient.mk Γ '' D = A := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro y hy
    obtain ⟨C, rfl⟩ := Quotient.exists_rep y
    exact ⟨C, hy, rfl⟩
  have hD : LocallySaturated Γ D := by
    intro B _
    rw [he]
    exact Eventually.of_forall fun _ h => h
  have hA : IsCompact (PolarizedQuotient.mk Γ '' D) := he.symm ▸ V.isCompact_polarizedPeriodImage hΓ hs hk _
  letI := PolarizedQuotient.t2Space (w := V.weight) (a := V.label) Γ hQ hI
  letI : CompactSpace (DomainQuotient Γ D) := isCompact_iff_compactSpace.mp hA
  have hm (t : M.Points) : V.polarizedPeriodMap hΓ t ∈ PolarizedQuotient.mk Γ '' D := by
    rw [he, show A = V.polarizedPeriodMap hΓ '' univ from V.polarizedPeriodImage_eq_image hΓ _]
    exact mem_image_of_mem _ (mem_univ t)
  rw [← V.domainSingular_eq hΓ D hm hQ hD hA.isClosed]
  intro d f hf
  exact V.analytic_domainSingular_plot_compact hΓ hQ hI hs hk hD hm hf

/-- Chow's theorem applied to the singular preimage. -/
theorem isClosed_periodSingular_preimage_compact :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.periodSingular hΓ) :=
  ProjectiveModel.PlotAnalyticSet.isClosed_of_projective
    (V.analytic_periodSingular_preimage_compact hΓ hQ hI hs hk) hk.projective hs.2

end ZilberPink.Coordinates.Variation
