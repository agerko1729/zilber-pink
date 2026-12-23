import ZilberPink.BBTIndexGrowth
import ZilberPink.BBTLegendreDescent
import ZilberPink.ACXGauge
import ZilberPink.DomainCoordinates
import ZilberPink.BBTExistScalar
import ZilberPink.BBTExistLine

/-!
# Pullback of controlled functions by the period map
-/

/-!
## Holomorphic descent and extension on a disk mapping onto a neighborhood
-/

namespace ZilberPink.RiemannCover.LineProjection

open Function Set Filter
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] (B : LineProjection Ω) (x : Ω)

structure Disk where
  u : ℂ → Ω
  center : u 0 = x
  cont : ∀ᶠ z in 𝓝 0, ContinuousAt u z
  covers : map u (𝓝 0) = 𝓝 x
  analytic : AnalyticAt ℂ (B.j ∘ u) 0

namespace Disk
variable {B x} (D : B.Disk x) {f : Ω → ℂ}

theorem map_proj : map (B.j ∘ D.u) (𝓝 0) = 𝓝 (B.j x) := by
  rw [← map_map,D.covers]
  exact le_antisymm (B.proper.continuous.tendsto _) (B.opens.nhds_le _)

theorem punctured : ∀ᶠ t in 𝓝[≠] (0 : ℂ), D.u t ∈ B.good := by
  have h := D.analytic.eventually_eq_or_eventually_ne (analyticAt_const (v := B.j x))
  rcases h with h|h
  · have he : ∀ᶠ t in 𝓝 (B.j x), t = B.j x := D.map_proj ▸ eventually_map.mpr h
    obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and (he.filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (B.j x) ≤ 𝓝 (B.j x)))).exists
    exact (ht he).elim
  have hg : Tendsto (B.j ∘ D.u) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (B.j x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(show Tendsto _ _ _ from D.map_proj.le).mono_left nhdsWithin_le_nhds,h⟩
  exact hg.eventually (Fuchsian.eventually_off B.P _)

theorem analytic_of_controlled (h : B.Controlled f) : AnalyticAt ℂ (f ∘ D.u) 0 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    (h.continuous.continuousAt.comp D.cont.self_of_nhds)
  filter_upwards [D.punctured,nhdsWithin_le_nhds D.cont,nhdsWithin_le_nhds D.analytic.eventually_analyticAt]
    with t ht hc ha
  obtain ⟨g,hg,he⟩ := h.germ _ ht
  exact ((hg.comp_of_eq ha rfl).congr (hc.eventually he.symm)).differentiableAt

theorem germ (hx : x ∈ B.good) (h : AnalyticAt ℂ (f ∘ D.u) 0) : B.Germ f x := by
  classical
  obtain ⟨U,hU,hi⟩ := B.ordinary x hx
  let g := fun t => if h : ∃ y ∈ U, B.j y = t then f h.choose else 0
  have he : f =ᶠ[𝓝 x] g ∘ B.j := by
    filter_upwards [hU] with y hy
    have hh : ∃ z ∈ U, B.j z = B.j y := ⟨y,hy,rfl⟩
    simp only [comp_apply,g,dif_pos hh]
    exact congrArg f (hi hy hh.choose_spec.1 hh.choose_spec.2.symm)
  refine ⟨g,?_,he⟩
  have hh : AnalyticAt ℂ (g ∘ B.j ∘ D.u) 0 :=
    h.congr ((show Tendsto _ _ _ from D.covers.le).eventually he)
  have hm : map (B.j ∘ D.u) (𝓝 0) = 𝓝 ((B.j ∘ D.u) 0) := by rw [comp_apply,D.center,D.map_proj]
  simpa only [comp_apply,D.center] using ComplexGerms.analyticAt_of_comp_open_curve D.analytic hm hh

end Disk
end
end ZilberPink.RiemannCover.LineProjection

/-!
## The holomorphic disk test in a one-dimensional Hodge domain
-/

namespace ZilberPink.Coordinates.Variation
open Set Filter Function DomainQuotient RiemannCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (ha : V.data.a (whole X) = 1) (B : LineProjection (DomainQuotient Γ (V.hodgeDomain z)))
    (hj : ∀ y, Holomorphic univ y B.j)

include hs hg hl ha hj in
theorem exists_projection_disk (y : DomainQuotient Γ (V.hodgeDomain z)) :
    ∃ L : B.Disk y, ∀ f : DomainQuotient Γ (V.hodgeDomain z) → ℂ,
      Holomorphic univ y f ↔ AnalyticAt ℂ (f ∘ L.u) 0 := by
  obtain ⟨C,rfl⟩ := surjective_project y
  have hp : Nonempty (Parameter C 1) := by
    have h := V.exists_hodgeParameter hs C
    rw [ha] at h
    exact h
  obtain ⟨L⟩ := hp
  obtain ⟨P⟩ := V.exists_integralPresentation hs hg hl
  have hd := (P.lattice.variation hs).hodgeDomain_locallySaturated P.isometry P.normalizes hs
  let l : ℂ → Vec 1 := fun t _ => t
  have hl' (t : ℂ) : AnalyticAt ℂ l t := AnalyticAt.pi fun _ => analyticAt_id
  have hr : AnalyticAt ℂ (fun u : Vec 1 => u 0) 0 := analyticAt_pi_iff.mp analyticAt_id 0
  have he (u : Vec 1) : l (u 0) = u := by funext i;fin_cases i;rfl
  let g := L.toQuotient Γ ∘ l
  have h₀ : g 0 = project C := congrArg project L.center
  have h (f : DomainQuotient Γ (V.hodgeDomain z) → ℂ) :
      Holomorphic univ (project C) f ↔ AnalyticAt ℂ (f ∘ g) 0 := by
    rw [L.holomorphic_univ_iff_of_identification P.acts P.isometry hd]
    constructor
    · exact fun ht => ht.comp_of_eq (hl' 0) rfl
    intro ht
    refine (ht.comp_of_eq hr rfl).congr (.of_forall fun u => ?_)
    exact congrArg (f ∘ L.toQuotient Γ) (he u)
  have hc : ∀ᶠ t in 𝓝 0, ContinuousAt g t := by
    filter_upwards [(hl' 0).continuousAt.eventually L.analytic.eventually_analyticAt] with t ht
    have hu : ContinuousAt L.lift (l t) := tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr ht.continuousAt)
    exact (P.identification.left.continuous.continuousAt.comp hu).comp (hl' t).continuousAt
  have hm : map g (𝓝 0) = 𝓝 (project C) := by
    apply le_antisymm (h₀ ▸ hc.self_of_nhds.tendsto)
    intro U hU
    have hU' : (L.toQuotient Γ ⁻¹' U) ∈ 𝓝 0 := by
      filter_upwards [hr.continuousAt.eventually (show ∀ᶠ t in 𝓝 0, g t ∈ U from hU)] with u hu
      change L.toQuotient Γ (l (u 0)) ∈ U at hu
      rwa [he] at hu
    exact mem_of_superset (L.covers_of_identification P.identification P.isometry hd hU')
      (image_preimage_subset _ _)
  exact ⟨⟨g,h₀,hc,hm,(h B.j).mp (hj _)⟩,h⟩

end
end ZilberPink.Coordinates.Variation

/-!
## Algebraicity of holomorphic functions controlled by a meromorphic scalar
-/

namespace ZilberPink
open Filter Set
open scoped Topology
noncomputable section

namespace RiemannCover
variable {f g : ℂ → ℂ}

theorem Grows.meromorphic (h : Grows g f) (hg : MeromorphicAt g 0)
    (hf : ∀ᶠ t in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ f t) : MeromorphicAt f 0 := by
  obtain ⟨C,k,_,hC⟩ := h
  obtain ⟨r,hr⟩ := hg
  simp only [sub_zero,smul_eq_mul] at hr
  let a := fun t : ℂ => t^(r*k+1) * f t
  let b := fun t : ℂ => ‖t‖ * (C * (‖t^r‖ + ‖t^r * g t‖)^k)
  have hb : ContinuousAt b 0 := continuousAt_id.norm.mul
    (continuousAt_const.mul (((continuousAt_id.pow _).norm.add hr.continuousAt.norm).pow _))
  have he (t : ℂ) : ‖a t‖ ≤ b t := by
    unfold a b
    rw [pow_succ,pow_mul,norm_mul,norm_mul,norm_pow,norm_mul]
    calc
      _ ≤ ‖t^r‖^k * ‖t‖ * (C * (1+‖g t‖)^k) :=
        mul_le_mul_of_nonneg_left (hC t) (by positivity)
      _ = _ := by rw [show ‖t^r‖ + ‖t^r‖ * ‖g t‖ = ‖t^r‖ * (1 + ‖g t‖) by ring,mul_pow]; ring
  have hc : ContinuousAt a 0 := by
    rw [ContinuousAt,show a 0 = 0 by simp [a],tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) he (by simpa [b] using hb.tendsto)
  have ha : AnalyticAt ℂ a 0 := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (hf.mono fun _ ht => ((analyticAt_id.pow _).mul ht).differentiableAt) hc
  exact ⟨r*k+1,by simpa [a] using ha⟩

end RiemannCover

namespace Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {f g : X → ℂ}

theorem regular_of_analytic_growth (hs : M.Smooth) (hf : ∀ x, M.GermAnalytic f x)
    (hg : M.MeromorphicEnds g) (hb : RiemannCover.Grows g f) :
    M.RegularInCharts (AffineLine.model ∅) (fun x => AffineLine.of (f x) (by simp)) := by
  apply regular_of_analytic_graph hs hf
  apply isClosed_scalarGraph hf
  intro u hu hm
  apply (hb.pull u).meromorphic (hg u hu hm)
  filter_upwards [eventually_mem_unitDisk] with t ht
  obtain ⟨j,hj,k,hk,he⟩ := hf (u t)
  apply (hk.comp_of_eq ((hu t ht).analytic_chart hj) rfl).congr
  have h := (M.eventually_point_iff (u t) (fun x => f (M.value x) = k (M.chart j (M.value x)))).mpr he
  exact ((hu t ht).continuousAt.eventually h).mono fun _ h' => h'.symm

end Coordinates.ProjectiveModel
end
end ZilberPink

/-! ## Regularity on the source -/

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
