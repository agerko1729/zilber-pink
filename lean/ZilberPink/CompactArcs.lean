import ZilberPink.CurveEquations

/-!
# Finitely many arc germs over a compact parameter space

Use a representative set for each arc image germ. The local
covering property then gives a finite subcover in the parameter
space that works for every neighborhood in the image filter.
-/

namespace ZilberPink.ComplexGerms

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem ZerosAt.singleton (x b : E) : ZerosAt {x} b := by
  classical
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let f := fun i y => e y i - e x i
  refine ⟨Finset.univ.image f, ?_, .of_forall fun y => ?_⟩
  · intro g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    exact (analyticAt_pi_iff.mp (e.analyticAt b) i).sub analyticAt_const
  simp only [Finset.forall_mem_image, Finset.mem_univ, forall_true_left, f, sub_eq_zero]
  exact e.injective.eq_iff.symm.trans funext_iff

private theorem exists_arc_germ {c : ℂ → E} {b : E} (hc : AnalyticAt ℂ c 0) (h₀ : c 0 = b) :
    ∃ S, ZerosAt S b ∧ 𝓝[S] b = map c (𝓝 0) := by
  by_cases h : ∃ᶠ t in 𝓝 0, c t ≠ c 0
  · exact h₀ ▸ exists_zerosAt_of_curve hc h
  push Not at h
  have he : c =ᶠ[𝓝 0] fun _ => b := h.mono fun _ hv => hv.trans h₀
  exact ⟨{b}, ZerosAt.singleton b b, by rw [nhdsWithin_singleton, map_congr he, Filter.map_const]⟩

/-- Finite unions of arc image germs have local analytic equations. -/
theorem zerosAt_of_arcs {ι : Type*} [Finite ι] {c : ι → ℂ → E} {b : E} {S : Set E}
    (ha : ∀ i, AnalyticAt ℂ (c i) 0) (h₀ : ∀ i, c i 0 = b)
    (he : 𝓝[S] b = ⨆ i, map (c i) (𝓝 0)) : ZerosAt S b := by
  classical
  letI := Fintype.ofFinite ι
  choose T hz ht using fun i => exists_arc_germ (ha i) (h₀ i)
  have h : ZerosAt (⋃ i, T i) b := by
    simpa using ZerosAt.biUnion Finset.univ T (fun i _ => hz i)
  have hf : 𝓝[⋃ i, T i] b = 𝓝[S] b := by rw [nhdsWithin_iUnion, he]; simp only [ht]
  exact h.congr ((nhdsWithin_eq_iff_eventuallyEq.mp hf).mono fun _ hg => iff_of_eq hg)

/-- A relation over a compact space is locally covered by arc germs
in its range. Finitely many suffice for the entire range germ. -/
theorem exists_arcs_of_compact {X : Type} [TopologicalSpace X] [CompactSpace X]
    {R : X → Set E} {b : E}
    (h : ∀ x, ∃ (ι : Type) (_ : Finite ι) (c : ι → ℂ → E),
      (∀ i, AnalyticAt ℂ (c i) 0) ∧ (∀ i, c i 0 = b) ∧ (∀ i, ∀ᶠ u in 𝓝 0, c i u ∈ ⋃ x, R x) ∧
      (∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ t in 𝓝 (x, b), t.2 ∈ R t.1 → ∃ i, ∃ u ∈ U, c i u = t.2)) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → ℂ → E), (∀ i, AnalyticAt ℂ (c i) 0) ∧
      (∀ i, c i 0 = b) ∧ 𝓝[⋃ x, R x] b = ⨆ i, map (c i) (𝓝 0) := by
  classical
  choose I hi c ha h₀ hs hcov using h
  letI (x : X) : Finite (I x) := hi x
  choose T _ hT using fun x i => exists_arc_germ (ha x i) (h₀ x i)
  have hpatch (x : X) :
      ∃ U ∈ 𝓝 x, ∀ᶠ y in 𝓝 b, ∀ z ∈ U, y ∈ R z → ∃ i, y ∈ T x i := by
    have ht : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ i, c x i u ∈ T x i := by
      apply eventually_all.mpr
      intro i
      change T x i ∈ map (c x i) (𝓝 0)
      rw [← hT]
      exact self_mem_nhdsWithin
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hcov x _ ht)
    refine ⟨U, hU, ?_⟩
    filter_upwards [hV] with y hy z hz h
    obtain ⟨i, u, hu, he⟩ := hUV (show (z, y) ∈ U ×ˢ V from ⟨hz, hy⟩) h
    change c x i u = y at he
    exact ⟨i, he ▸ hu i⟩
  choose U hU hv using hpatch
  obtain ⟨F, _, hF⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  let J := Σ x : ↥F, I x.val
  let g := fun j : J => c j.1.val j.2
  refine ⟨J, inferInstance, g, fun j => ha _ _, fun j => h₀ _ _, le_antisymm ?_ ?_⟩
  · intro W hW
    have ht : ∀ᶠ y in 𝓝 b, ∀ j : J, y ∈ T j.1.val j.2 → y ∈ W := by
      apply eventually_all.mpr
      intro j
      apply eventually_nhdsWithin_iff.mp
      change W ∈ 𝓝[T j.1.val j.2] b
      rw [hT]
      exact (le_iSup (fun j => map (g j) (𝓝 0)) j) hW
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [ht, (eventually_all_finset F).mpr (fun x _ => hv x)] with y ht hv hy
    obtain ⟨z, hz⟩ := mem_iUnion.mp hy
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hF (mem_univ z))
    obtain ⟨i, hi⟩ := hv x hx z hzx hz
    exact ht ⟨⟨x, hx⟩, i⟩ hi
  · refine iSup_le fun j => tendsto_nhdsWithin_iff.mpr ⟨?_, hs _ _⟩
    simpa only [h₀] using (ha j.1.val j.2).continuousAt.tendsto

end ZilberPink.ComplexGerms
