import ZilberPink.PGSmooth

/-!
# Locally closed graph embeddings

The diagonal has linear equations in Segre coordinates. Thus
the graph of a regular map is closed over its actual source.
Replacing the source by its projective ambient space makes
the graph a locally closed subspace.
-/

namespace ZilberPink.Coordinates

open Set Topology

namespace ProjectiveModel

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
  (M : ProjectiveModel X n) (N : ProjectiveModel T m)

theorem isClosed_segre_diagonal : IsClosed {u : M.Product M | u.fst = u.snd} := by
  let L (i j : Fin n) : Vec (n * n) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (Segre.index i j) : Vec (n * n) →ₗ[ℂ] ℂ) - LinearMap.proj (Segre.index j i)
  have hL (u : M.Product M) (i j : Fin n) :
      L i j ((M.segre M).rep u) = 0 ↔ M.rep u.fst i * M.rep u.snd j = M.rep u.fst j * M.rep u.snd i := by
    simp only [L, LinearMap.sub_apply, LinearMap.proj_apply, segre_rep_index, sub_eq_zero]
  have he : {u : M.Product M | u.fst = u.snd} =
      ⋂ i, ⋂ j, {u | L i j ((M.segre M).rep u) = 0} := by
    ext u
    simp only [mem_setOf_eq, mem_iInter, hL]
    constructor
    · intro h i j
      rw [h, mul_comm]
    · intro h
      obtain ⟨j, hj⟩ := Segre.exists_nonzero (M.nonzero u.snd)
      obtain ⟨i, hi⟩ := Segre.exists_nonzero (M.nonzero u.fst)
      have hn : M.rep u.fst j ≠ 0 := left_ne_zero_of_mul ((h i j).symm.trans_ne (mul_ne_zero hi hj))
      refine M.injective _ _ (M.rep u.fst j / M.rep u.snd j) (div_ne_zero hn hj) (funext fun k => ?_)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
      exact h k j
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => (M.segre M).isClosed_rep_ker (L i j)

variable {M N} {f g : X → T}

theorem RegularInCharts.isClosed_equalizer (hf : M.RegularInCharts N f) (hg : M.RegularInCharts N g) :
    IsClosed {x | f x = g x} :=
  N.isClosed_segre_diagonal.preimage (hf.segreMk hg).continuous

theorem RegularInCharts.isClosedEmbedding_graph (hf : M.RegularInCharts N f) :
    IsClosedEmbedding (fun x => (Product.mk x (f x) : M.Product N)) := by
  let i : X → M.Product N := fun x => Product.mk x (f x)
  have he : range i = {u | f u.fst = u.snd} := by
    ext u
    exact ⟨fun ⟨x, hx⟩ => by rw [← hx]; rfl, fun h => ⟨u.fst, Product.ext rfl h⟩⟩
  have hi : IsEmbedding i :=
    IsEmbedding.of_comp (M.regular_id.segreMk hf).continuous (M.regular_fst N).continuous IsEmbedding.id
  refine ⟨hi, ?_⟩
  change IsClosed (range i)
  rw [he]
  exact (hf.comp (M.regular_fst N)).isClosed_equalizer (M.regular_snd N)

end ProjectiveModel

namespace ModelObj

variable (S B : ModelObj)

/-- Record the source point and the value of the given map. -/
noncomputable def ambientGraph (f : S.X → B.X) (x : S.X) : (S.ambient.product B).X :=
  ProjectiveModel.Product.mk (S.intoAmbient x) (f x)

theorem ambientGraph_stable (hb : B.M.StableOverAlgebraics) :
    (S.ambient.product B).M.StableOverAlgebraics :=
  S.ambient.M.stableOverAlgebraics_segre B.M S.ambient_stable hb

variable {f : S.X → B.X} (hf : S.M.RegularInCharts B.M f)

include hf

theorem regular_ambientGraph : S.M.RegularInCharts (S.ambient.product B).M (S.ambientGraph B f) :=
  S.regular_intoAmbient.segreMk hf

theorem isEmbedding_ambientGraph : IsEmbedding (S.ambientGraph B f) :=
  (S.intoAmbient_coordinates.segre_right B.M).isEmbedding.comp hf.isClosedEmbedding_graph.isEmbedding

theorem isLocallyClosed_range_ambientGraph : IsLocallyClosed (range (S.ambientGraph B f)) := by
  let g := fun x : S.X => (ProjectiveModel.Product.mk x (f x) : S.M.Product B.M)
  let i := fun u : S.M.Product B.M =>
    (ProjectiveModel.Product.mk (S.intoAmbient u.fst) u.snd : S.ambient.M.Product B.M)
  have hi := S.intoAmbient_coordinates.segre_right B.M
  change IsLocallyClosed (range (i ∘ g))
  rw [range_comp]
  exact hf.isClosedEmbedding_graph.isClosed_range.isLocallyClosed.image
    hi.isEmbedding.isInducing hi.isLocallyClosed_range

end ModelObj
end ZilberPink.Coordinates
