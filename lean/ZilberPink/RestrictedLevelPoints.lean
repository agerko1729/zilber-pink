import ZilberPink.PointOrbitBound
import ZilberPink.OrbitBoundDominance

/-! The point bound is unchanged by a dominant regular map of equal dimensions. -/

namespace ZilberPink.Coordinates.Variation

open Function Set
variable {A B : ModelObj} {f : A.X → B.X} {r : ℕ} (V : Variation B.M r)

theorem openPointBound_iff_pullback_of_dimension (hf : A.M.RegularInCharts B.M f)
    (hd : DenseRange f) (hm : sdim (whole A.X) = sdim (whole B.X)) :
    V.OpenPointBound ↔ (V.pullback hf).OpenPointBound := by
  have he := hf.imageClosure_whole hd
  have ha := (V.pullback_ranks hf B.smooth (whole A.X)).2
  rw [he] at ha
  constructor
  · rintro ⟨U,hU,hn,hb⟩
    obtain ⟨t,ht⟩ := hd.exists_mem_open hU hn
    refine ⟨f ⁻¹' U,hU.preimage hf.continuous,⟨t,ht⟩,fun x hx => ?_⟩
    rw [ha,hm,V.pullback_pointOrbitRank]
    exact hb (f x) hx
  rintro ⟨U,hU,⟨t,ht⟩,hb⟩
  let S := (f '' U)ᶜ
  have hn : ¬ (whole B.X : Set B.X) ⊆ closure S := by
    intro h
    have hu : (whole A.X : Set A.X) ∩ f ⁻¹' S ⊆ Uᶜ := fun a ha' hh => ha'.2 ⟨a,hh,rfl⟩
    have h' := hf.subset_closed_of_dense_image (whole A.X) (H := S) (by rw [he]; exact subset_univ _)
      (he.symm ▸ h) hU.isClosed_compl hu
    exact h' (mem_univ t) ht
  obtain ⟨y,_,hy⟩ := not_subset.mp hn
  refine ⟨(closure S)ᶜ,isClosed_closure.isOpen_compl,⟨y,hy⟩,fun x hx => ?_⟩
  have him : x ∈ f '' U := by
    by_contra h
    exact hx (subset_closure h)
  obtain ⟨u,hu,rfl⟩ := him
  rw [← ha,← hm]
  exact hb u hu

end ZilberPink.Coordinates.Variation
