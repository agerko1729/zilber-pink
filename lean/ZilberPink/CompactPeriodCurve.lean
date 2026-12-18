import ZilberPink.CenteredSlicePlot
import ZilberPink.CompactArcs
import ZilberPink.RankOneCurve
import ZilberPink.SliceBranches
import ZilberPink.SliceRank

/-!
# The lifted period image of a compact base in period rank at most one

Choose a local lift at each source point above the central
class. All other nearby lifts differ by finite stabilizer
translates. Compactness assembles the resulting analytic
curve germs into a finite description of the whole image.
-/

namespace ZilberPink.Coordinates.Variation

open ComplexGerms Filter Module Set PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {z : X}
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (C : polarizedFrames V.weight V.label (V.Q z))

private theorem arc_of_slice (hp : V.data.p (whole X) ≤ 1) {f : Vec d → Mat r}
    (ha : AnalyticAt ℂ f 0) (h₀ : f 0 = 1)
    (hf : ∀ᶠ t in 𝓝 0, f t ∈ flagSlice V.label (V.chosenImage hΓ (whole X)) C.val) :
    ∃ c : ℂ → Mat r, AnalyticAt ℂ c 0 ∧ c 0 = 1 ∧ map c (𝓝 0) = map f (𝓝 0) := by
  by_cases h : ∃ᶠ t in 𝓝 0, f t ≠ f 0
  · have hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ f t).toLinearMap.range ≤ 1 := by
      filter_upwards [V.eventually_rank_slice_le hΓ (whole X) C.property.1 ha hf] with t ht
      exact_mod_cast ht.trans hp
    obtain ⟨c, hc, hc₀, _, he⟩ := exists_curve_of_rank_le_one ha hr h
    exact ⟨c, hc, hc₀.trans h₀, he⟩
  push Not at h
  have hh : f =ᶠ[𝓝 0] fun _ => (1 : Mat r) := h.mono fun _ he => he.trans h₀
  exact ⟨fun _ => 1, analyticAt_const, rfl, by rw [map_congr hh, Filter.map_const, Filter.map_const]⟩

private def sliceFiber (x : M.Points) : Set (Mat r) :=
  slicePreimage Γ C univ {V.polarizedPeriodMap hΓ x}

private theorem slice_union :
    slicePreimage Γ C univ (V.polarizedPeriodImage hΓ (whole X)) = ⋃ x, V.sliceFiber hΓ C x := by
  rw [V.polarizedPeriodImage_eq_image]
  ext R
  constructor
  · rintro ⟨T, ⟨x, _, he⟩, rfl⟩
    exact mem_iUnion.mpr ⟨x, T, he.symm, rfl⟩
  · intro h
    obtain ⟨x, T, he, rfl⟩ := mem_iUnion.mp h
    exact ⟨T, ⟨x, mem_univ _, he.symm⟩, rfl⟩

include hQ hI in
private theorem local_period_arcs (hs : M.Smooth) (hp : V.data.p (whole X) ≤ 1) (x : M.Points) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → ℂ → Mat r),
      (∀ i, AnalyticAt ℂ (c i) 0) ∧ (∀ i, c i 0 = 1) ∧
      (∀ i, ∀ᶠ u in 𝓝 0, c i u ∈ ⋃ y, V.sliceFiber hΓ C y) ∧
      (∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ t in 𝓝 (x, (1 : Mat r)),
        t.2 ∈ V.sliceFiber hΓ C t.1 → ∃ i, ∃ u ∈ U, c i u = t.2) := by
  classical
  letI := t2Space (w := V.weight) (a := V.label) Γ hQ hI
  by_cases he : V.polarizedPeriodMap hΓ x = PolarizedQuotient.mk Γ C
  swap
  · refine ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, fun _ _ => ?_⟩
    let p := (x, (1 : Mat r))
    have h₁ := ((V.continuous_polarizedPeriodMap hΓ hs).tendsto x).comp (continuous_fst.tendsto p)
    have h₂ := ((isOpenQuotientMap Γ hQ).continuous.tendsto C).comp
      ((tendsto_lowerFrame_one C).comp (continuous_snd.tendsto p))
    filter_upwards [(h₁.prodMk_nhds h₂).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with t ht hm
    exact (ht (lowerFrame_spec hm).2.1.symm).elim
  let A := V.polarizedPeriodImage hΓ (whole X)
  let S := slicePreimage Γ C univ A
  have heS : S = flagSlice V.label (V.chosenImage hΓ (whole X)) C.val := by
    simp only [S, A, polarizedPeriodImage, V.slicePreimage_chosenPeriodMap hΓ hQ, inter_univ]
  have hun : S = ⋃ y, V.sliceFiber hΓ C y := V.slice_union hΓ C
  have hsub (y : M.Points) : V.sliceFiber hΓ C y ⊆ S := hun.symm ▸ subset_iUnion _ y
  obtain ⟨P⟩ := hs.2.exists_local_plot (M.value x)
  obtain ⟨F, hF, hF₀, hm⟩ := V.exists_centered_slice_plot hΓ hQ C P.plot (by rwa [P.center, M.point_value])
  obtain ⟨ι, hi, b, hb, hrel⟩ := exists_local_symmetries C hQ hI A
  have ht : Tendsto F (𝓝 0) (𝓝 1) := by simpa only [hF₀] using hF.continuousAt.tendsto
  have hs' (i : ι) : ∀ᶠ t in 𝓝 0, (b i ∘ F) t ∈ S := by
    filter_upwards [hm, ht.eventually (hb i).2.2] with t h h'
    exact h' (hsub _ h)
  have hcur (i : ι) : ∃ c : ℂ → Mat r, AnalyticAt ℂ c 0 ∧ c 0 = 1 ∧ map c (𝓝 0) = map (b i ∘ F) (𝓝 0) :=
    V.arc_of_slice hΓ C hp ((hb i).1.comp_of_eq hF hF₀)
      ((congrArg (b i) hF₀).trans (hb i).2.1) (heS ▸ hs' i)
  choose c ha h₀ hmap using hcur
  refine ⟨ι, hi, c, ha, h₀, ?_, fun U hU => ?_⟩
  · intro i
    rw [← hun]
    change S ∈ map (c i) (𝓝 0)
    rw [hmap]
    exact hs' i
  have hc (i : ι) : ∀ᶠ t in 𝓝 0, b i (F t) ∈ c i '' U := by
    change c i '' U ∈ map (b i ∘ F) (𝓝 0)
    rw [← hmap]
    exact image_mem_map hU
  obtain ⟨E, hE, W, hW, hEW⟩ := mem_nhds_prod_iff.mp hrel
  have hh : ∀ᶠ y in 𝓝 x, ∃ R ∈ E, R ∈ V.sliceFiber hΓ C y ∧ ∀ i, b i R ∈ c i '' U := by
    apply (M.eventually_point_iff (M.value x) _).mpr
    apply P.near_of_eventually
    filter_upwards [ht.eventually hE, hm, eventually_all.mpr hc] with t h h' h''
    exact ⟨F t, h, h', h''⟩
  filter_upwards [(continuous_fst.tendsto (x, (1 : Mat r))).eventually hh,
    (continuous_snd.tendsto (x, (1 : Mat r))).eventually hW] with t ht hW hT
  obtain ⟨R, hR, hR', hcov⟩ := ht
  obtain ⟨i, he⟩ := hEW (show (R, t.2) ∈ E ×ˢ W from ⟨hR, hW⟩) (hsub _ hR') (hsub _ hT)
    ((lowerFrame_spec hR').2.1.trans (lowerFrame_spec hT).2.1.symm)
  obtain ⟨u, hu, hcu⟩ := hcov i
  exact ⟨i, u, hu, hcu.trans he⟩

include hQ hI in
theorem exists_compact_period_arcs (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (hp : V.data.p (whole X) ≤ 1) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → ℂ → Mat r), (∀ i, AnalyticAt ℂ (c i) 0) ∧
      (∀ i, c i 0 = 1) ∧ 𝓝[slicePreimage Γ C univ (V.polarizedPeriodImage hΓ (whole X))] 1 =
        ⨆ i, map (c i) (𝓝 0) := by
  letI := M.compactSpace_points_iff.mpr hk
  rw [V.slice_union]
  exact exists_arcs_of_compact (V.local_period_arcs hΓ hQ hI C hs hp)

end ZilberPink.Coordinates.Variation