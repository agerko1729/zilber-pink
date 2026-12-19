import ZilberPink.RelativeMaximalPoints
import ZilberPink.ABXInverse

/-!
# Pushing maximal singleton drops to an image closure on a dense open
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

variable {B : ModelObj} {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f)

theorem maximalDrops_generic_image (hi : Injective f) :
    ∃ D : Set B.X, IsClosed D ∧ D ≠ univ ∧ ∀ x ∈ (V.pullback hf).maximalPointDrops,
      x ∉ D → f x ∈ V.maximalDropsIn (hf.imageClosure (whole B.X)) := by
  let W := V.pullback hf
  let Y := hf.imageClosure (whole B.X)
  have hdim : sdim Y = sdim (whole B.X) := hf.sdim_imageClosure_eq_of_injOn _ hi.injOn
  have ha : W.data.e (whole B.X) = V.data.e Y := by
    rw [source_defect_sdim,source_defect_sdim,(V.pullback_ranks hf A.smooth _).2,hdim]
  obtain ⟨D,hD,hp,hr⟩ := hf.exists_large_inverse_image (whole B.X)
  refine ⟨D,hD,hp.ne,fun x hx hn => ?_⟩
  have hx' : W.data.e (point x) = V.data.e (point (f x)) := by
    rw [source_defect_point,source_defect_point,V.pullback_pointOrbitRank]
  refine ⟨subset_closure ⟨x,mem_univ _,rfl⟩,hx'.symm.trans_lt (hx.1.trans_le ha.le),fun Z hZ hz hd => ?_⟩
  have hq : hf.imageClosure (point x) ≤ Z :=
    closure_minimal (image_subset_iff.mpr (singleton_subset_iff.mpr hz)) Z.isClosed
  obtain ⟨C,hc,_,hle,hd'⟩ := hr (point x) Z (le_whole _) (fun h => hn (h rfl)) hq hZ
  have hm : sdim Z ≤ sdim C := by
    change sdim (whole B.X) + sdim Z - sdim Y ≤ sdim C at hd'
    omega
  have ht : W.data.e C ≤ V.data.e Z := by
    rw [source_defect_sdim,source_defect_sdim,(V.pullback_ranks hf A.smooth _).2]
    exact sub_le_sub (V.domain_mono hle) hm
  have he : C = point x := hx.2 C (hc rfl) ((ht.trans_lt hd).trans_le ha.ge)
  rw [he,B.point_dim] at hm
  have hh : point (f x) ≤ Z := singleton_subset_iff.mpr hz
  by_contra hn'
  have hk := sdim_strictMono A.smooth.1 (lt_of_le_of_ne hh (Ne.symm hn'))
  rw [A.point_dim] at hk
  exact hk.not_ge hm

theorem maximalDrops_image_dense (hi : Injective f) (h : Dense (V.pullback hf).maximalPointDrops) :
    (hf.imageClosure (whole B.X) : Set A.X) ⊆ closure (V.maximalDropsIn (hf.imageClosure (whole B.X))) := by
  obtain ⟨D,hd,hp,hr⟩ := V.maximalDrops_generic_image hf hi
  let T := f ⁻¹' closure (V.maximalDropsIn (hf.imageClosure (whole B.X)))
  have hT : IsClosed T := isClosed_closure.preimage hf.continuous
  refine closure_minimal (image_subset_iff.mpr fun x _ => ?_) isClosed_closure
  by_contra hn
  obtain ⟨y,hy,hD,ht⟩ := h.exists_mem_open (hd.isOpen_compl.inter hT.isOpen_compl)
    (nonempty_preirreducible_inter hd.isOpen_compl hT.isOpen_compl (nonempty_compl.mpr hp) ⟨x,hn⟩)
  exact ht (subset_closure (hr y hy hD))

end Variation
end
end ZilberPink.Coordinates
