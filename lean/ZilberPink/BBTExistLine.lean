import ZilberPink.BBTExistModular

/-!
# A regular algebraic period factor when the quotient is the analytic affine line
-/

namespace ZilberPink.Coordinates.Variation
open Legendre AffineLine Filter Set DomainQuotient
open scoped Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) {z : X}
    {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hp : V.data.p (whole X) ≤ 1)
    (E : DomainQuotient Γ (V.hodgeDomain z) ≃ₜ ℂ)
    (he : ∀ b, Holomorphic univ b E)

include hl hp he in
theorem regular_linePeriod : M.RegularInCharts JTarget
    (fun x => of (E (V.hodgePeriodMap hg hs (M.point x))) (by simp)) := by
  let f := E ∘ V.hodgePeriodMap hg hs ∘ M.point
  have ha (x) : M.GermAnalytic f x := by
    let v : ℂ → Vec 1 := fun t _ => t
    let b := V.hodgePeriodMap hg hs (M.point x)
    have ht : AnalyticAt ℂ v (E b) := AnalyticAt.pi fun _ => analyticAt_id
    have hh := V.germAnalytic_of_domainHolomorphic hs hg hl ((he b).comp (mem_univ b) ht)
    exact hh.comp (analyticAt_pi_iff.mp analyticAt_id 0)
  have hc (c) : IsClosed (f ⁻¹' {c}) := by
    by_cases ht : c ∈ range f
    swap
    · rw [show f ⁻¹' {c} = ∅ from subset_empty_iff.mp fun y hy => (ht ⟨y,hy⟩).elim]
      exact isClosed_empty
    obtain ⟨t,rfl⟩ := ht
    have heq : f ⁻¹' {f t} = V.chosenPeriodMap hg ⁻¹' {V.chosenPeriodMap hg t} := by
      ext y
      exact E.injective.eq_iff.trans (V.hodgePeriodMap_eq_iff hs hg y t)
    rw [heq]
    exact V.isClosed_domain_fiber_one hs hg hl hp _
  exact ProjectiveModel.regular_of_analytic_closed_fibers hs ha hc

def linePeriodFactor
    (hi : ∀ {k} (v : DomainQuotient Γ (V.hodgeDomain z) → Vec k) (t : ℂ),
      Holomorphic univ (E.symm t) v → AnalyticAt ℂ (v ∘ E.symm) t) :
    V.AlgebraicPeriodFactor hs hg JTarget := by
  let e := jCoord.trans E.symm
  refine ⟨_,V.regular_linePeriod hs hg hl hp E he,e,e.isClosedEmbedding,?_,?_⟩
  · intro x
    exact E.symm_apply_apply _
  intro t
  obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hg hl (e (JTarget.point t))
  let v := L.coord ∘ E.symm
  have ha : AnalyticAt ℂ v (coord t) := hi L.coord _ (L.holomorphic _ L.mem)
  obtain ⟨g,hg',hh⟩ := L.factors _ L.mem univ E (he _)
  refine ⟨0,k,L,fun u => v (u 1),fun u => ![1,g u],one_ne_zero,?_,?_,?_⟩
  · have hc : AnalyticAt ℂ (fun u : Vec 2 => u 1) (JTarget.chart 0 t) :=
      analyticAt_pi_iff.mp analyticAt_id 1
    exact ha.comp_of_eq hc (by simp [JTarget])
  · apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact hg'
  filter_upwards [(e.continuous.tendsto _).eventually hh] with u hu
  have h' := (hu (mem_univ _)).trans (E.apply_symm_apply (jCoord u))
  change v _ = _ ∧ ![1,g _] = _
  rw [h',show JTarget.chart 0 (JTarget.value u) = ![1,jCoord u] from chart_zero _]
  exact ⟨rfl,rfl⟩

end
end ZilberPink.Coordinates.Variation
