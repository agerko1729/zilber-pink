import ZilberPink.ComparisonClosureSample
import ZilberPink.AAWFamily

/-!
# Projection of sampled components

When a regular map in normalized charts is coordinate
selection, the arithmetic components of the samples project
dominantly to the corresponding components of the images.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.SampleLocus

open Filter Set MvPolynomial Precision
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → X} {f : X → T} {j : Fin n} {i : Fin m}

private theorem projection_congr {z : ℕ → Vec n} {w : ℕ → Vec m}
    (G : Locus.MaximalSystem L u z) (H : Locus.MaximalSystem L u w) (e : Fin m ↪ Fin n)
    (hu : Tendsto u (L : Filter ℕ) atTop) (he : ∀ᶠ a in (L : Filter ℕ), w a = z a ∘ e) :
    ∀ᶠ a in (L : Filter ℕ), ∀ p, rename e p ∈ (G.prime a).asIdeal ↔ p ∈ (H.prime a).asIdeal := by
  obtain ⟨A⟩ := Locus.exists_maximalSystem hu (fun a => z a ∘ e)
  have h := A.exact_projection_mem H (Function.Embedding.refl _) hu (he.mono fun _ h => h.symm)
  filter_upwards [G.exact_projection e A hu,h,H.exact_projection_mem G e hu he] with a ht h hr p
  refine ⟨fun hp => ?_,hr p⟩
  have ha : p ∈ (A.prime a).asIdeal := by rw [← ht]; exact hp
  have hh : rename id p ∈ (H.prime a).asIdeal := h p ha
  simpa using hh

theorem project (A : M.SampleLocus L u j x) (B : N.SampleLocus L u i (f ∘ x))
    (hm : M.StableOverAlgebraics) (hn : N.StableOverAlgebraics) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hf : M.RegularInCharts N f) (e : Fin m ↪ Fin n)
    (he : ∀ v, M.rep v j ≠ 0 → N.rep (f v) i ≠ 0 ∧ N.chart i (f v) = M.chart j v ∘ e) :
    ∀ᶠ a in (L : Filter ℕ), hf.imageClosure (A.Y a) = B.Y a := by
  have hh := projection_congr A.N B.N e hu (A.valid.mono (fun a h => (he _ h).2))
  filter_upwards [hh,A.member,A.valid,A.prime_eq hu hm,B.member,B.valid,B.prime_eq hu hn]
    with a hh ha hj hA hb hi hB
  rw [hA,hB] at hh
  apply le_antisymm
  · refine closure_minimal (image_subset_iff.mpr ?_) (B.Y a).isClosed
    apply M.subset_closed_of_near ((B.Y a).isClosed.preimage hf.continuous) ha
    refine ⟨j,hj,univ,univ_mem,fun y hy _ hY => N.mem_of_chartIdeal (he y hy).1 fun p hp => ?_⟩
    rw [(he y hy).2,← eval_rename]
    exact (M.mem_chartIdeal _ _ _).mp ((hh p).mpr hp) y hY hy
  apply N.subset_closed_of_near (hf.imageClosure (A.Y a)).isClosed hb
  refine ⟨i,hi,univ,univ_mem,fun y hy _ hY => N.mem_of_chartIdeal hy fun p hp => ?_⟩
  have ht : rename e p ∈ M.chartIdeal j (A.Y a : Set X) := by
    apply (M.mem_chartIdeal _ _ _).mpr
    intro v hv hvj
    rw [eval_rename,← (he v hvj).2]
    exact (N.mem_chartIdeal _ _ _).mp hp _ (subset_closure (mem_image_of_mem f hv)) (he v hvj).1
  exact (N.mem_chartIdeal _ _ _).mp ((hh p).mp ht) y hY hy

variable {y : ℕ → M.Product N} (A : (M.segre N).SampleLocus L u (Segre.index j i) y)
    (hm : M.StableOverAlgebraics) (hn : N.StableOverAlgebraics) (hu : Tendsto u (L : Filter ℕ) atTop)
include hm hn hu

theorem project_fst (B : M.SampleLocus L u j (Product.fst ∘ y)) :
    ∀ᶠ a in (L : Filter ℕ), (M.regular_fst N).imageClosure (A.Y a) = B.Y a := by
  let e : Fin n ↪ Fin (n*m) := ⟨fun t => Segre.index t i,fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  apply A.project B (M.stableOverAlgebraics_segre N hm hn) hm hu (M.regular_fst N) e
  intro v hv
  obtain ⟨hl,hr⟩ := (M.segre_nonzero_iff N).mp hv
  exact ⟨hl,(M.segre_chart_col N hr).symm⟩

theorem project_snd (B : N.SampleLocus L u i (Product.snd ∘ y)) :
    ∀ᶠ a in (L : Filter ℕ), (M.regular_snd N).imageClosure (A.Y a) = B.Y a := by
  let e : Fin m ↪ Fin (n*m) := ⟨Segre.index j,fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩
  apply A.project B (M.stableOverAlgebraics_segre N hm hn) hn hu (M.regular_snd N) e
  intro v hv
  obtain ⟨hl,hr⟩ := (M.segre_nonzero_iff N).mp hv
  exact ⟨hr,(M.segre_chart_row N hl).symm⟩

end
end ZilberPink.Coordinates.ProjectiveModel.SampleLocus
