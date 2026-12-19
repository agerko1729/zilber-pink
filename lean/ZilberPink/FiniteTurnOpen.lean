import ZilberPink.FiniteTurnEquation
import ZilberPink.ACPLocus

/-!
# The Zariski open of limit periods

The proper extension on the locus of cluster values has
Zariski-open domain in a smooth compactification with
coordinate boundary. Its complement is locally principal
along every holomorphic plot of the compactification.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set ProjectiveModel
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} (V : Variation (M.restrictOpen ho) r)
    (hs : (M.restrictOpen ho).Smooth) {z : U} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

namespace PartialPeriodExtension

variable {V hs hΓ} (E : V.PartialPeriodExtension hs hΓ)

include hl in
theorem principal_complement (hb : M.CoordinateBoundary U) : M.PlotPrincipal (M.point ⁻¹' E.B)ᶜ := by
  classical
  intro k f hf
  by_cases hx : f 0 ∈ U
  · refine ⟨fun _ => 1,analyticAt_const,?_⟩
    filter_upwards [hf.continuousAt_point.eventually (E.isOpen.eventually_mem (E.subset hx))] with t ht
    exact iff_of_false (not_not.mpr ht) one_ne_zero
  obtain ⟨d,L,hL⟩ := hb (f 0) hx
  obtain ⟨I,hI⟩ := E.exists_face_equation hl L.plot hL
  let b := L.q ∘ M.chart L.j ∘ f
  have ha : AnalyticAt ℂ b 0 := L.analytic.comp_of_eq (hf.analytic_chart (L.recovers.self (mem_univ _)).1) rfl
  have h₀ : b 0 = 0 := L.origin
  have ht : Tendsto b (𝓝 0) (𝓝 0) := by rw [← h₀]; exact ha.continuousAt
  refine ⟨fun t => ∏ i ∈ I,b t i,Finset.analyticAt_fun_prod I (fun i _ => analyticAt_pi_iff.mp ha i),?_⟩
  filter_upwards [hf.eventually_of_near L.recovers,ht.eventually hI] with t hrec he
  rw [show L.g (b t) = f t from (hrec (mem_univ _)).2,← Finset.prod_ne_zero_iff] at he
  change M.point (f t) ∉ E.B ↔ _
  exact he.not.trans not_not

include hl in
theorem isOpen_domain [IrreducibleSpace X] (ht : M.Smooth) (hk : M.ClassicallyCompact) (hb : M.CoordinateBoundary U) :
    IsOpen (M.point ⁻¹' E.B) := by
  have h : M.PlotPrincipal (M.point ⁻¹' E.B)ᶜ := E.principal_complement hl hb
  exact isClosed_compl_iff.mp (PlotAnalyticSet.isClosed_of_projective h.analytic hk.projective ht.2)

include hl in
theorem isProperMap (hk : M.ClassicallyCompact) : IsProperMap (E.g ∘ (Subtype.val : E.B → M.Points)) := by
  letI := M.compactSpace_points_iff.mpr hk
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_iff_continuousAt.mpr (fun x =>
    (E.continuous x.val x.property).comp continuous_subtype_val.continuousAt),fun K hK => ?_⟩
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' ((E.g ∘ (Subtype.val : E.B → M.Points)) ⁻¹' K) = E.B ∩ E.g ⁻¹' K := by
    ext x
    exact ⟨fun ⟨y,hy,h⟩ => h ▸ ⟨y.property,hy⟩,fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  rw [he]
  exact (E.closed K hK).isCompact

end PartialPeriodExtension

include hl in
theorem exists_proper_extension_of_crossing [IrreducibleSpace X]
    (ht : M.Smooth) (hk : M.ClassicallyCompact) (hb : M.CoordinateBoundary U) :
    ∃ E : V.PartialPeriodExtension hs hΓ, IsOpen (M.point ⁻¹' E.B) ∧
      IsProperMap (E.g ∘ (Subtype.val : E.B → M.Points)) ∧
      closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole U)) = E.g '' E.B := by
  obtain ⟨E⟩ := V.exists_partialPeriodExtension hs hΓ hl hb
  exact ⟨E,E.isOpen_domain hl ht hk hb,E.isProperMap hl hk,E.image_closure_eq hl hk⟩

end ZilberPink.Coordinates.Variation
