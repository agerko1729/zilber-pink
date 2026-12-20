import ZilberPink.BBTIndexDomain
import ZilberPink.BBTIndexMeromorphic
import ZilberPink.BBTExistLine

/-!
# Pullback of controlled functions by the period map
-/

namespace ZilberPink.Coordinates.Variation

open Set Function DomainQuotient RiemannCover
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (ha : V.data.a (whole X) = 1) (B : LineProjection (DomainQuotient Γ (V.hodgeDomain z)))
    (hj : ∀ y, Holomorphic univ y B.j)
    {f : DomainQuotient Γ (V.hodgeDomain z) → ℂ}

include hl in
private theorem scalar_period_germ (hf : ∀ y, Holomorphic univ y f) (x : X) :
    M.GermAnalytic (f ∘ V.hodgePeriodMap hg hs ∘ M.point) x := by
  let v : ℂ → Vec 1 := fun t _ => t
  let b := V.hodgePeriodMap hg hs (M.point x)
  have ht : AnalyticAt ℂ v (f b) := AnalyticAt.pi fun _ => analyticAt_id
  have hh := V.germAnalytic_of_domainHolomorphic hs hg hl ((hf b).comp (mem_univ b) ht)
  exact hh.comp (analyticAt_pi_iff.mp analyticAt_id 0)

include ha hl in
private theorem closed_domain_value (y : DomainQuotient Γ (V.hodgeDomain z)) :
    IsClosed ((V.hodgePeriodMap hg hs ∘ M.point) ⁻¹' {y}) := by
  by_cases h : y ∈ range (V.hodgePeriodMap hg hs ∘ M.point)
  swap
  · rw [show _ ⁻¹' {y} = ∅ from subset_empty_iff.mp fun x hx => (h ⟨x,hx⟩).elim]
    exact isClosed_empty
  obtain ⟨t,rfl⟩ := h
  have he : (V.hodgePeriodMap hg hs ∘ M.point) ⁻¹' {V.hodgePeriodMap hg hs (M.point t)} =
      V.chosenPeriodMap hg ⁻¹' {V.chosenPeriodMap hg t} := by
    ext x
    exact V.hodgePeriodMap_eq_iff hs hg x t
  simp only [comp_apply,he]
  exact V.isClosed_domain_fiber_one hs hg hl ((V.period_le_domain _).trans_eq ha) _

include hs hg hl ha hj in
theorem holomorphic_controlled (h : B.Controlled f) (y) : Holomorphic univ y f := by
  obtain ⟨D,hD⟩ := V.exists_projection_disk hs hg hl ha B hj y
  exact (hD f).mpr (D.analytic_of_controlled h)

include hl ha hj in
theorem regular_controlled (h : B.Controlled f) :
    M.RegularInCharts (AffineLine.model ∅)
      (fun x => AffineLine.of (f (V.hodgePeriodMap hg hs (M.point x))) (by simp)) := by
  let g := V.hodgePeriodMap hg hs ∘ M.point
  have hc (t : ℂ) : IsClosed ((B.j ∘ g) ⁻¹' {t}) := by
    have he : (B.j ∘ g) ⁻¹' {t} = ⋃ y ∈ B.j ⁻¹' {t}, g ⁻¹' {y} := by
      ext x
      exact ⟨fun h => mem_iUnion₂.mpr ⟨g x,h,rfl⟩,fun h => by
        obtain ⟨v,hv,he⟩ := mem_iUnion₂.mp h
        exact (congrArg B.j he).trans hv⟩
    rw [he]
    exact (B.finite t).isClosed_biUnion fun y _ => V.closed_domain_value hs hg hl ha y
  have ht := ProjectiveModel.meromorphicEnds_of_closed_fibers (V.scalar_period_germ hs hg hl hj) hc
  exact ProjectiveModel.regular_of_analytic_growth hs
    (V.scalar_period_germ hs hg hl (V.holomorphic_controlled hs hg hl ha B hj h)) ht (h.growth.pull g)

end
end ZilberPink.Coordinates.Variation
