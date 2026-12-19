import ZilberPink.ACSEquation
import ZilberPink.ACPLocus
import ZilberPink.DomainPullback

/-!
# Principal pullbacks in period rank at most one

Use separating coordinates of the original, possibly ramified,
domain quotient. Their rank estimate comes from an integral
presentation. A scalar equation in these coordinates then
suffices for any analytic subset along every source plot.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient ComplexGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (hp : V.data.p (whole X) ≤ 1) {A : Set (DomainQuotient Γ (V.hodgeDomain z))}

include hl hp

theorem exists_domain_equation (ha : AnalyticSubset A) {x : X}
    (hx : V.hodgePeriodMap hΓ hs (M.point x) ∈ A) :
    ∃ f : X → ℂ, M.GermAnalytic f x ∧
      M.Near x (fun t => V.hodgePeriodMap hΓ hs (M.point t) ∈ A ↔ f t = 0) := by
  obtain ⟨R⟩ := V.exists_integralPresentation hs hΓ hl
  let W := R.lattice.variation hs
  let hΓ' := R.lattice.monodromyGroup_le hs hΓ
  let P := V.hodgePeriodMap hΓ hs
  obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (P (M.point x))
  let F := L.coord ∘ P ∘ M.point
  let U := (P ∘ M.point) ⁻¹' L.region
  let S := L.coord '' (A ∩ L.region)
  have heq (u t : M.Points) : P t = P u ↔ W.hodgePeriodMap hΓ' hs t = W.hodgePeriodMap hΓ' hs u := by
    rw [← R.periodMap_eq hΓ,← R.periodMap_eq hΓ]
    exact R.identification.homeo.injective.eq_iff.symm
  have ho (u : X) (hu : u ∈ U) : M.Near u (· ∈ U) :=
    (M.eventually_point_iff u (fun y => P y ∈ L.region)).mp
      (((V.continuous_hodgePeriodMap hΓ hs).tendsto _).eventually (L.isOpen.mem_nhds hu))
  have hn (u : X) (hu : u ∈ U) :
      M.GermAnalytic F u ∧ M.Near u (fun t => F t = F u ↔ t ∈ W.flagFiber u u) := by
    refine ⟨V.germAnalytic_of_domainHolomorphic hs hΓ hl (L.holomorphic _ hu),?_⟩
    refine ((ho u hu).and (W.near_polarizedPeriod_eq_iff hΓ' R.isometry R.integral hs (W.covers u))).mono fun t ht => ?_
    have he : F t = F u ↔ P (M.point t) = P (M.point u) :=
      ⟨L.injective ht.1 hu,congrArg L.coord⟩
    exact he.trans ((heq _ _).trans (Subtype.ext_iff.trans ht.2))
  have hm (u : X) (hu : u ∈ U) : P (M.point u) ∈ A ↔ F u ∈ S :=
    ⟨fun h => ⟨_,⟨h,hu⟩,rfl⟩,fun ⟨v,⟨hh,hv⟩,he⟩ => (show v = P (M.point u) from L.injective hv hu he) ▸ hh⟩
  have hS : ZerosAt S (F x) := V.zerosAt_embeddingChart_image hs hΓ hl L L.mem ha hx
  have haF := (hn x L.mem).1
  obtain ⟨B⟩ := hs.2.exists_local_plot x
  have hf : AnalyticAt ℂ (F ∘ B.g) 0 := (B.center.symm ▸ haF).plot B.plot
  have hW : W.data.p (whole X) ≤ 1 := by rw [R.lattice.data_eq hs]; exact hp
  have hr := (W.rank_separating_period_coordinates hs B ((ho x L.mem).mono hn)).1
  have h₀ : (F ∘ B.g) 0 = F x := congrArg F B.center
  obtain ⟨q,hq,he⟩ := exists_equation_of_rank_le_one hf (hr.mono fun _ h => h.trans (by omega))
    (h₀.symm ▸ hS) (h₀.symm ▸ (hm x L.mem).mp hx)
  have hnear : M.Near x (fun t => F t ∈ S ↔ q (F t) = 0) := B.near_of_eventually he
  exact ⟨q ∘ F,haF.comp (h₀ ▸ hq),((ho x L.mem).and hnear).mono fun t ht => (hm t ht.1).trans ht.2⟩

theorem principal_domain_preimage (ha : AnalyticSubset A) :
    M.PlotPrincipal ((V.hodgePeriodMap hΓ hs ∘ M.point) ⁻¹' A) := by
  intro d g hg
  by_cases h : V.hodgePeriodMap hΓ hs (M.point (g 0)) ∈ A
  · obtain ⟨f,hf,he⟩ := V.exists_domain_equation hs hΓ hl hp ha h
    exact ⟨f ∘ g,hf.plot hg,hg.eventually_of_near he⟩
  have ht := (V.continuous_hodgePeriodMap hΓ hs).continuousAt.comp hg.continuousAt_point
  refine ⟨fun _ => 1,analyticAt_const,?_⟩
  filter_upwards [ht.tendsto.eventually (ha.1.isOpen_compl.mem_nhds h)] with t ht
  exact iff_of_false ht one_ne_zero

end ZilberPink.Coordinates.Variation
