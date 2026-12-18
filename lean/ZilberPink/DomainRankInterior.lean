import ZilberPink.FullDomain
import ZilberPink.GraphDifferential
import ZilberPink.SliceRank

/-!
# Interior and dimension in the domain quotient

Full period rank is equivalent to nonempty interior of the
attained image. When that image is closed it then fills the
domain quotient. No compactness of the source is required.
-/

namespace ZilberPink.Coordinates

open Set Filter Module DomainQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {r d k : ℕ}

private theorem flagRank_le_parameter_rank {a : Fin r → ℤ} {F : Vec d → Mat r}
    {B : Vec k → Mat r} {q : Vec d → Vec k}
    (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hf₀ : (F 0).det ≠ 0)
    (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) (hb₀ : (B 0).det ≠ 0)
    (hq : AnalyticAt ℂ q 0) (hq₀ : q 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, ∀ p, step a (B (q t)) p = step a (F t) p) :
    flagRank a F ≤ finrank ℂ (fderiv ℂ q 0).toLinearMap.range := by
  have hc : flagKernel a (B ∘ q) = flagKernel a F := flagKernel_eq
    (fun i j => (hb i j).comp_of_eq hq hq₀) (by rwa [Function.comp_apply, hq₀]) hf hf₀ he
  have hker : (fderiv ℂ q 0).toLinearMap.ker ≤ (flagDerivative a F).ker := by
    intro v hv
    change fderiv ℂ q 0 v = 0 at hv
    change flagDerivative a F v = 0
    rw [flagDerivative_eq_zero_iff hf₀, ← hc]
    have h : (0 : Vec k) ∈ flagKernel a B := (flagDerivative_eq_zero_iff hb₀ _).mp (map_zero _)
    simpa only [flagKernel, mem_setOf_eq, tangent_comp_analytic hb hq hq₀, Function.comp_apply, hq₀, hv] using h
  have h₁ := Submodule.finrank_mono hker
  have h₂ := (fderiv ℂ q 0).toLinearMap.finrank_range_add_finrank_ker
  have h₃ := (flagDerivative a F).finrank_range_add_finrank_ker
  unfold flagRank
  omega

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
  (hs : M.Smooth) {Y : Subvariety X}

theorem project_mem_periodImage_iff (C : V.hodgeDomain z) :
    project C ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y ↔ C.val.val ∈ V.chosenImage hΓ Y := by
  constructor
  · exact fun h => ⟨⟨C.val.val, C.val.property.1⟩, h, rfl⟩
  · rintro ⟨B, hB, he⟩
    have he' : B = ⟨C.val.val, C.val.property.1⟩ := Subtype.ext he
    rw [he'] at hB
    exact hB

include hs in
theorem periodImage_subset_hodgeDomain_frames : V.periodImage Y z ⊆ frames (V.hodgeDomain z) := by
  rintro B ⟨hb, x, _, γ, he⟩
  exact V.hodgeDomain_flagInvariant z _ ⟨_, V.transportedFrame_mem_hodgeDomain hs γ, rfl⟩ B hb
    (fun p => (he p).trans (V.step_transportedFrame γ p).symm)

variable (ho : IsOpenQuotientMap (project (Γ := Γ) (D := V.hodgeDomain z)))

include hs ho in
theorem interior_domainPeriodImage_of_rank (hr : V.data.p Y = V.data.a (whole X)) :
    (interior (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)).Nonempty := by
  classical
  letI := M.pathConnected_points
  obtain ⟨d, F, hf, hm, ha⟩ := (V.periodImage_isGreatest Y z).1
  let D := V.hodgeDomain z
  have hl : ∀ᶠ t in 𝓝 0, F t ∈ frames D :=
    hm.mono fun _ h => V.periodImage_subset_hodgeDomain_frames hs h
  obtain ⟨B, hB, he⟩ := hl.self_of_nhds
  let C : D := ⟨B, hB⟩
  obtain ⟨L⟩ := V.exists_hodgeParameter hs C
  let E : Vec d → D := fun t => if h : F t ∈ frames D then ⟨h.choose, h.choose_spec.1⟩ else C
  have heq : ∀ᶠ t in 𝓝 0, (E t).val.val = F t := by
    filter_upwards [hl] with t ht
    simp only [E, dif_pos ht]
    exact ht.choose_spec.2
  have hF : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hf i)
  have ht : Tendsto E (𝓝 0) (𝓝 C) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun t => (E t).val.val) (𝓝 0) (𝓝 B.val)
    rw [he]
    exact (tendsto_congr' heq).mpr hF.continuousAt.tendsto
  let q := L.param ∘ F
  let G := fun t => (L.lift t).val.val
  have hq : AnalyticAt ℂ q 0 := L.analyticParam.comp_of_eq hF he.symm
  have hq₀ : q 0 = 0 := (congrArg L.param he.symm).trans L.param_center
  have heflag : ∀ᶠ t in 𝓝 0, ∀ p, step V.label (G (q t)) p = step V.label (F t) p := by
    filter_upwards [ht.eventually L.recovers, heq] with t h he
    rwa [he] at h
  have hG (i j) : AnalyticAt ℂ (fun t => G t i j) 0 :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp L.analytic i) j
  have hsurj : (fderiv ℂ q 0).toLinearMap.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hh := flagRank_le_parameter_rank hf hm.self_of_nhds.1 hG (L.lift 0).val.property.1 hq hq₀ heflag
    have hu := (fderiv ℂ q 0).toLinearMap.range.finrank_le
    have hk : finrank ℂ (Vec (V.data.a (whole X)).toNat) = (V.data.a (whole X)).toNat := by simp
    omega
  have hlift : ∀ᶠ t in 𝓝 0, L.toQuotient Γ t ∈ V.domainPeriodImage hΓ D Y := by
    rw [← hq₀, ← hq.hasStrictFDerivAt.map_nhds_eq_of_surj hsurj, eventually_map]
    filter_upwards [ht.eventually (L.eventually_recovers_class (Γ := Γ)), heq, hm] with t he ht hm
    change L.toQuotient Γ (L.param (F t)) ∈ V.domainPeriodImage hΓ D Y
    rw [← ht, he]
    apply (V.project_mem_periodImage_iff hΓ _).mpr
    rw [ht]
    exact V.periodImage_subset_chosenImage hΓ Y hm
  refine ⟨project C, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset (V.covers_domain ho L hlift) (fun _ ⟨_, h, he⟩ => he ▸ h)

include hs ho in
theorem interior_domainPeriodImage_iff :
    (interior (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)).Nonempty ↔
      V.data.p Y = V.data.a (whole X) := by
  refine ⟨?_, V.interior_domainPeriodImage_of_rank hΓ hs ho⟩
  rintro ⟨p, hp⟩
  obtain ⟨C, rfl⟩ := surjective_project p
  obtain ⟨R, q, hR, hq, h₀, he, _⟩ := V.hodgeDomain_regular hs z C
  have hleft : q ∘ R =ᶠ[𝓝 0] id := he.mono fun _ h => h.2
  have hinj : Function.Injective (fderiv ℂ R 0) := by
    have h : Function.Injective (fderiv ℂ (q ∘ R) 0) := by
      rw [hleft.fderiv_eq, fderiv_id]
      exact Function.injective_id
    rw [fderiv_comp 0 (h₀.symm ▸ hq.differentiableAt) hR.differentiableAt] at h
    exact fun _ _ hh => h (congrArg (fderiv ℂ q (R 0)) hh)
  have ht : Tendsto (fun t => C.val.val * R t) (𝓝 0) (𝓝 C.val.val) := by
    have h : ContinuousAt (fun t => C.val.val * R t) 0 := continuousAt_const.mul hR.continuousAt
    simpa only [h₀, mul_one] using h.tendsto
  have hn : ∀ᶠ B in 𝓝 C, B.val.val ∈ V.chosenImage hΓ Y := by
    filter_upwards [(ho.continuous.tendsto C).eventually (mem_interior_iff_mem_nhds.mp hp)] with B hB
    exact (V.project_mem_periodImage_iff hΓ B).mp hB
  rw [nhds_subtype, nhds_subtype] at hn
  obtain ⟨U, hU, hu⟩ := mem_comap.mp hn
  obtain ⟨W, hW, hw⟩ := mem_comap.mp hU
  have hm : ∀ᶠ t in 𝓝 0, R t ∈ flagSlice V.label (V.chosenImage hΓ Y) C.val.val := by
    filter_upwards [he, ht.eventually hW] with t he ht
    obtain ⟨⟨hd, hl, B, hB, heq⟩, _⟩ := he
    have hh : B.val ∈ V.chosenImage hΓ Y := hu (a := ⟨B, hB⟩) (hw (a := B) (show B.val ∈ W by rwa [heq]))
    exact ⟨hd, hl, heq ▸ hh⟩
  have h := V.rank_slice_le hΓ Y C.val.property.1 hR hm
  have heq : finrank ℂ (fderiv ℂ R 0).toLinearMap.range = (V.data.a (whole X)).toNat := by
    simpa using LinearMap.finrank_range_of_inj (f := (fderiv ℂ R 0).toLinearMap) hinj
  rw [heq] at h
  exact le_antisymm ((V.period_mono (le_whole Y)).trans (V.period_le_domain _)) (by omega)

include hs ho in
theorem full_domainPeriodImage_iff :
    V.domainPeriodImage hΓ (V.hodgeDomain z) Y = univ ↔
      IsClosed (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) ∧ V.data.p Y = V.data.a (whole X) := by
  rw [← V.interior_domainPeriodImage_iff hΓ hs ho]
  constructor
  · intro h
    letI := V.pathConnectedSpace_hodgeDomain hs z Γ
    rw [h, interior_univ]
    exact ⟨isClosed_univ, univ_nonempty⟩
  · exact fun h => V.full_domainPeriodImage_of_interior hΓ hs ho h.1 h.2

theorem full_domainPeriodImage_of_closed (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hc : IsClosed (V.domainPeriodImage hΓ (V.hodgeDomain z) Y))
    (hr : V.data.p Y = V.data.a (whole X)) : V.domainPeriodImage hΓ (V.hodgeDomain z) Y = univ :=
  (V.full_domainPeriodImage_iff hΓ hs (V.isOpenQuotientMap_domain hs hΓ hl)).mpr ⟨hc, hr⟩

end Variation
end ZilberPink.Coordinates
