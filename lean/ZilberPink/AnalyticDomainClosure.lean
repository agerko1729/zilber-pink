import ZilberPink.DomainRankInterior

/-!
# Analytic closure of a full-dimensional period image

It suffices that the closure have local holomorphic equations
when pulled back to flag parameters before quotienting. The
equations are needed also at classes outside the attained image.
The conclusion is density of the attained periods.
-/

namespace ZilberPink

open Set Filter
open scoped Topology

theorem ComplexGerms.ZerosAt.mem_interior_of_closure_interior
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    {S : Set E} {x : E} (h : ZerosAt S x) (hx : x ∈ closure (interior S)) : x ∈ interior S := by
  obtain ⟨F, ha, he⟩ := h
  have hana : ∀ᶠ y in 𝓝 x, ∀ f ∈ F, AnalyticAt ℂ f y :=
    (eventually_all_finset _).mpr fun f hf => (ha f hf).eventually_analyticAt
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (he.and hana)
  obtain ⟨w, hw, hw'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually (Metric.ball_mem_nhds _ hε)).exists
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  apply (hsub hy).1.mpr
  intro f hf
  have ha' : AnalyticOnNhd ℂ f (Metric.ball x ε) := fun _ h' => (hsub h').2 f hf
  have hzero : f =ᶠ[𝓝 w] 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hw, Metric.isOpen_ball.mem_nhds hw'] with t ht ht'
    exact (hsub ht').1.mp ht f hf
  exact ha'.eqOn_zero_of_preconnected_of_eventuallyEq_zero (Metric.isConnected_ball hε).isPreconnected hw' hzero hy

namespace Coordinates

open ComplexGerms DomainQuotient
open scoped Matrix.Norms.Elementwise

namespace DomainQuotient

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}

/-- A closed subset cut out at each of its classes by finitely
many holomorphic equations in local flag parameters. -/
def AnalyticSubset (A : Set (DomainQuotient Γ D)) : Prop :=
  IsClosed A ∧ ∀ (C : D), project C ∈ A → ∀ (k : ℕ) (L : Parameter C k),
    ZerosAt (L.toQuotient Γ ⁻¹' A) 0

theorem AnalyticSubset.univ : AnalyticSubset (Set.univ : Set (DomainQuotient Γ D)) := by
  refine ⟨isClosed_univ, fun _ _ _ _ => ?_⟩
  exact ⟨∅, by simp, by simp⟩

end DomainQuotient

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
  (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
  {A : Set (DomainQuotient Γ (V.hodgeDomain z))} {Y : Subvariety X}

include hs hΓ hl

theorem analyticSubset_of_holomorphic_equations (hc : IsClosed A)
    (he : ∀ p ∈ A, ∃ F : Finset (DomainQuotient Γ (V.hodgeDomain z) → ℂ),
      (∀ f ∈ F, Holomorphic univ p f) ∧ ∀ᶠ q in 𝓝 p, q ∈ A ↔ ∀ f ∈ F, f q = 0) :
    AnalyticSubset A := by
  classical
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  refine ⟨hc, fun C hC k L => ?_⟩
  obtain ⟨F, hf, he⟩ := he (project C) hC
  refine ⟨F.image (· ∘ L.toQuotient Γ), ?_, ?_⟩
  · rintro _ hf'
    obtain ⟨f, hm, rfl⟩ := Finset.mem_image.mp hf'
    exact (L.holomorphic_univ_iff_of_identification P.acts P.isometry
      ((P.lattice.variation hs).hodgeDomain_locallySaturated P.isometry P.normalizes hs) f).mp (hf f hm)
  · have ht : Tendsto (L.toQuotient Γ) (𝓝 0) (𝓝 (project C)) := by
      have h := (V.isOpenQuotientMap_domain hs hΓ hl).continuous.continuousAt.comp L.continuousAt_lift
      simpa only [Parameter.toQuotient, Function.comp_apply, L.center] using h.tendsto
    filter_upwards [ht.eventually he] with t ht
    simpa only [mem_preimage, Finset.forall_mem_image, Function.comp_apply] using ht

omit hΓ hl in
theorem analyticSubset_eq_univ_of_interior
    (ho : IsOpenQuotientMap (project (Γ := Γ) (D := V.hodgeDomain z)))
    (ha : AnalyticSubset A) (hn : (interior A).Nonempty) : A = univ := by
  have hcl : IsClosed (interior A) := by
    apply isClosed_of_closure_subset
    intro p hp
    obtain ⟨C, rfl⟩ := surjective_project p
    obtain ⟨L⟩ := V.exists_hodgeParameter hs C
    let T := L.toQuotient Γ ⁻¹' A
    have hT : ZerosAt T 0 := ha.2 C (closure_minimal interior_subset ha.1 hp) _ L
    have hm : 0 ∈ closure (interior T) := by
      refine mem_closure_iff_nhds.mpr fun U hU => ?_
      have hv := V.covers_domain ho L (inter_mem hU L.analytic.eventually_analyticAt)
      obtain ⟨_, ⟨t, ⟨ht, hF⟩, rfl⟩, hq⟩ := mem_closure_iff_nhds.mp hp _ hv
      have hf : ContinuousAt (L.toQuotient Γ) t := ho.continuous.continuousAt.comp
        (tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr hF.continuousAt))
      exact ⟨t, ht, mem_interior_iff_mem_nhds.mpr (hf (mem_interior_iff_mem_nhds.mp hq))⟩
    have h := mem_interior_iff_mem_nhds.mp (hT.mem_interior_of_closure_interior hm)
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (V.covers_domain ho L h) (image_preimage_subset _ _))
  letI := V.pathConnectedSpace_hodgeDomain hs z Γ
  have he := (isClopen_iff.mp ⟨hcl, isOpen_interior⟩).resolve_left hn.ne_empty
  exact eq_univ_of_forall fun x => interior_subset (he.symm ▸ mem_univ x)

theorem full_domainPeriodImage_closure_of_analytic
    (ha : AnalyticSubset (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)))
    (hr : V.data.p Y = V.data.a (whole X)) :
    closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) = univ := by
  have ho := V.isOpenQuotientMap_domain hs hΓ hl
  exact V.analyticSubset_eq_univ_of_interior hs ho ha
    ((V.interior_domainPeriodImage_of_rank hΓ hs ho hr).mono (interior_mono subset_closure))

/-- At full rank this analytic-closure hypothesis is also necessary. -/
theorem analytic_domainPeriodImage_closure_iff (hr : V.data.p Y = V.data.a (whole X)) :
    AnalyticSubset (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) ↔
      closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) = univ :=
  ⟨fun h => V.full_domainPeriodImage_closure_of_analytic hs hΓ hl h hr, fun h => h.symm ▸ AnalyticSubset.univ⟩

end Variation
end Coordinates
end ZilberPink
