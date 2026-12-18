import ZilberPink.QuotientRegularDefs

/-!
# Comparing quotient regularity with open slice charts

In any open slice chart, the relative holomorphic functions
are exactly those given by holomorphic extensions in its matrix
coordinates. This identifies the two notions of regularity wherever
such a chart exists. Torsion-freeness and integrality suffice for
charts at all points.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open ComplexGerms Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)}
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
  {C : polarizedFrames w a Q} {U : Set (Mat r)} (hC : IsSliceChart Γ C U)
  (R : sliceDomain C U) {A : Set (PolarizedQuotient w a Q Γ)}

include hQ hC in
theorem frameHolomorphic_slice_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : PolarizedQuotient w a Q Γ → E} :
    FrameHolomorphic A (sliceClass Γ C U R) v ↔ ∃ F : Mat r → E, AnalyticAt ℂ F R.val ∧
      ∀ᶠ T in 𝓝 R, sliceClass Γ C U T ∈ A → F T.val = v (sliceClass Γ C U T) := by
  change FrameHolomorphic A (mk Γ (sliceFrame C U R)) v ↔ _
  rw [frameHolomorphic_iff hQ]
  constructor
  · rintro ⟨F, hf, he⟩
    let L := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ C.val)
    have hc : Continuous (sliceFrame C U) := (continuous_const.mul continuous_subtype_val).subtype_mk _
    exact ⟨F ∘ L, hf.comp_of_eq (L.analyticAt _) rfl, (hc.tendsto R).eventually he⟩
  · rintro ⟨F, hf, he⟩
    let q := LowerGauge.sliceCoordinates a C.val
    have hn := hC.normalizes R
    have heq : q (C.val * R.val) = R.val := by
      obtain ⟨T, ht, hh⟩ := hn.self_of_nhds
      exact ht.symm.trans (congrArg Subtype.val (hC.isOpenEmbedding.injective hh))
    refine ⟨F ∘ q, hf.comp_of_eq (hC.analytic R) heq, ?_⟩
    rw [nhds_subtype] at he
    obtain ⟨W, hW, hw⟩ := mem_comap.mp he
    have ht : Tendsto (fun B : polarizedFrames w a Q => q B.val) (𝓝 (sliceFrame C U R)) (𝓝 R.val) := by
      rw [← heq]
      exact (hC.analytic R).continuousAt.tendsto.comp (continuous_subtype_val.tendsto _)
    filter_upwards [hn, ht.eventually hW] with B hB hW hA
    obtain ⟨T, ht, he⟩ := hB
    have hv := hw (a := T) (show T.val ∈ W by rwa [ht]) (he.symm ▸ hA)
    simpa only [Function.comp_apply, he, ht] using hv

include hC in
private theorem exists_inverse :
    ∃ q : PolarizedQuotient w a Q Γ → sliceDomain C U,
      (∀ T, q (sliceClass Γ C U T) = T) ∧
      Tendsto q (𝓝 (sliceClass Γ C U R)) (𝓝 R) ∧
      ∀ᶠ y in 𝓝 (sliceClass Γ C U R), sliceClass Γ C U (q y) = y := by
  classical
  let q := fun y => if h : y ∈ range (sliceClass Γ C U) then h.choose else R
  have hr (y) (h : y ∈ range (sliceClass Γ C U)) : sliceClass Γ C U (q y) = y := by
    simpa only [q, dif_pos h] using h.choose_spec
  have hl (T) : q (sliceClass Γ C U T) = T :=
    hC.isOpenEmbedding.injective (hr _ (mem_range_self T))
  refine ⟨q, hl, ?_, ?_⟩
  · intro W hW
    change ∀ᶠ y in 𝓝 (sliceClass Γ C U R), q y ∈ W
    filter_upwards [hC.isOpenEmbedding.isOpenMap.image_mem_nhds hW] with y hy
    obtain ⟨T, ht, rfl⟩ := hy
    rwa [hl]
  · exact mem_of_superset (hC.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _)) hr

include hQ hC in
private theorem to_slice (h : RegularQuotient A (sliceClass Γ C U R) k) :
    RegularAt (slicePreimage Γ C U A) R.val k := by
  obtain ⟨f, g, hf, hg, hf₀, hg₀, hm, hr, ht⟩ := h
  obtain ⟨q, hq, hqc, hq'⟩ := exists_inverse hC R
  let ψ := fun t => (q (g t)).val
  have ha : AnalyticAt ℂ ψ 0 := by
    change AnalyticAt ℂ (fun t i j => (q (g t)).val i j) 0
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    apply ht (fun y => (q y).val i j)
    refine (frameHolomorphic_slice_iff hQ hC R).mpr ⟨fun T => T i j, ?_, ?_⟩
    · have hi : AnalyticAt ℂ (fun T : Mat r => T) R.val := analyticAt_id
      exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hi i) j
    · exact .of_forall fun T _ => by rw [hq]
  obtain ⟨F, hF, he⟩ := (frameHolomorphic_slice_iff hQ hC R).mp hf
  have hgt : Tendsto g (𝓝 0) (𝓝 (sliceClass Γ C U R)) := by simpa only [hg₀] using hg.tendsto
  refine ⟨ψ, F, ha, hF, by simp only [ψ, hg₀, hq], ?_, ?_⟩
  · filter_upwards [hm, hgt.eventually hq', (hqc.comp hgt).eventually he] with t hm hq' he
    have hb : sliceClass Γ C U (q (g t)) ∈ A := hq'.symm ▸ hm.1
    refine ⟨⟨q (g t), hb, rfl⟩, ?_⟩
    exact (he hb).trans ((congrArg f hq').trans hm.2)
  · have hh : ∀ᶠ T in 𝓝 R, sliceClass Γ C U T ∈ A → ψ (F T.val) = T.val := by
      filter_upwards [he, (hC.isOpenEmbedding.continuous.tendsto R).eventually hr] with T he hr hT
      simp only [ψ, he hT, hr hT, hq]
    rw [nhds_subtype] at hh
    obtain ⟨W, hW, hw⟩ := mem_comap.mp hh
    filter_upwards [hW] with y hy hm
    obtain ⟨T, hT, rfl⟩ := hm
    exact hw hy hT

include hQ hC in
private theorem of_slice (h : RegularAt (slicePreimage Γ C U A) R.val k) :
    RegularQuotient A (sliceClass Γ C U R) k := by
  classical
  obtain ⟨ψ, F, hψ, hF, hψ₀, hm, hr⟩ := h
  obtain ⟨q, hq, hqc, hq'⟩ := exists_inverse hC R
  let u := fun t => if h : ψ t ∈ sliceDomain C U then ⟨ψ t, h⟩ else R
  have hu (t) (T : sliceDomain C U) (h : ψ t = T.val) : u t = T := by
    have ht : ψ t ∈ sliceDomain C U := h.symm ▸ T.property
    simp only [u, dif_pos ht]
    exact Subtype.ext h
  have hu₀ : u 0 = R := hu 0 R hψ₀
  have he : ∀ᶠ t in 𝓝 0, (u t).val = ψ t ∧ sliceClass Γ C U (u t) ∈ A := by
    filter_upwards [hm] with t ht
    obtain ⟨T, hT, he⟩ := ht.1
    rw [hu t T he.symm]
    exact ⟨he, hT⟩
  have ht : Tendsto u (𝓝 0) (𝓝 R) := by
    apply tendsto_subtype_rng.mpr
    have hh : Tendsto ψ (𝓝 0) (𝓝 R.val) := by simpa only [hψ₀] using hψ.continuousAt.tendsto
    exact hh.congr' (he.mono fun _ h => h.1.symm)
  let f := fun y => F (q y).val
  let g := sliceClass Γ C U ∘ u
  have hf : FrameHolomorphic A (sliceClass Γ C U R) f :=
    (frameHolomorphic_slice_iff hQ hC R).mpr ⟨F, hF, .of_forall fun T _ => by simp only [f, hq]⟩
  have hg₀ : g 0 = sliceClass Γ C U R := congrArg (sliceClass Γ C U) hu₀
  have hg : ContinuousAt g 0 := by
    change Tendsto g _ _
    rw [hg₀]
    exact (hC.isOpenEmbedding.continuous.tendsto R).comp ht
  refine ⟨f, g, hf, hg, ?_, hg₀, ?_, ?_, ?_⟩
  · simp only [f, hq, ← hψ₀, hm.self_of_nhds.2]
  · filter_upwards [he, hm] with t he hm
    exact ⟨he.2, by simp only [f, g, Function.comp_apply, hq, he.1, hm.2]⟩
  · filter_upwards [hq', ((continuous_subtype_val.tendsto R).comp hqc).eventually hr] with y he hr hA
    have hmem : (q y).val ∈ slicePreimage Γ C U A :=
      ⟨q y, show sliceClass Γ C U (q y) ∈ A by rwa [he], rfl⟩
    exact (congrArg (sliceClass Γ C U) (hu _ (q y) (hr hmem))).trans he
  · intro v hv
    obtain ⟨L, hL, hl⟩ := (frameHolomorphic_slice_iff hQ hC R).mp hv
    apply (hL.comp_of_eq hψ hψ₀).congr
    filter_upwards [he, ht.eventually hl] with t he hl
    exact (congrArg L he.1.symm).trans (hl he.2)

include hQ hC in
theorem regularQuotient_slice_iff (A : Set (PolarizedQuotient w a Q Γ)) (k : ℕ) :
    RegularQuotient A (sliceClass Γ C U R) k ↔ RegularAt (slicePreimage Γ C U A) R.val k :=
  ⟨to_slice hQ hC R, of_slice hQ hC R⟩

include hQ in
theorem RegularInSlice.regularQuotient {x : PolarizedQuotient w a Q Γ} (h : RegularInSlice A x k) :
    RegularQuotient A x k := by
  obtain ⟨C, U, R, hc, rfl, h⟩ := h
  exact of_slice hQ hc R h

include hQ in
/-- For torsion-free groups of integral isometries the relative
function criterion agrees everywhere with the open slice criterion. -/
theorem regularQuotient_iff (hI : ∀ e ∈ Γ, e.integral) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (A : Set (PolarizedQuotient w a Q Γ)) (x : PolarizedQuotient w a Q Γ) (k : ℕ) :
    RegularQuotient A x k ↔ RegularInSlice A x k := by
  obtain ⟨D, rfl⟩ := Quotient.exists_rep x
  obtain ⟨W, hW⟩ := exists_openEmbedding_slice Γ hQ hI hfree D
  obtain ⟨T, he⟩ := center_mem_range_sliceClass Γ D W hW.one_mem
  change RegularQuotient A (mk Γ D) k ↔ RegularInSlice A (mk Γ D) k
  rw [← he, regularInSlice_iff hQ hW]
  exact regularQuotient_slice_iff hQ hW T A k

end ZilberPink.Coordinates.PolarizedQuotient
