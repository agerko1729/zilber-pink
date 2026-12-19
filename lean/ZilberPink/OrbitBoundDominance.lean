import ZilberPink.ABXInverse
import ZilberPink.ABYDimension
import ZilberPink.SliceDominanceDense
import ZilberPink.OrbitBoundProjection

/-!
# The generic orbit bound along a dominant regular map
-/

namespace ZilberPink.Coordinates.Variation

open Function Set

variable {A B : ModelObj} {f : A.X → B.X} {r : ℕ} (V : Variation B.M r)
    (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f)

include hd in
theorem openOrbitBound_iff_pullback :
    V.OpenOrbitBound ↔ (V.pullback hf).OpenOrbitBound := by
  have he := hf.imageClosure_whole hd
  constructor
  · rintro ⟨U,hU,hn,hu⟩
    obtain ⟨E,hE,hp,hr⟩ := hf.generic_relative_dim (whole A.X)
    have ho := hU.preimage hf.continuous
    obtain ⟨x,hx⟩ := hd.exists_mem_open hU hn
    obtain ⟨y,_,hy,hy'⟩ := (whole A.X).isIrreducible.2 _ _ ho hE.isOpen_compl
      ⟨x,mem_univ _,hx⟩ (not_subset.mp hp)
    refine ⟨f ⁻¹' U ∩ Eᶜ,ho.inter hE.isOpen_compl,⟨y,hy,hy'⟩,?_⟩
    rintro Y ⟨t,ht,hU',hE'⟩
    have hs := hr Y (le_whole Y) (fun h => hE' (h ht))
    have h := hu (hf.imageClosure Y) ⟨f t,subset_closure ⟨t,ht,rfl⟩,hU'⟩
    rw [he] at hs
    rw [(V.pullback_ranks hf B.smooth _).2,(V.pullback_ranks hf B.smooth _).2,he]
    omega
  rintro ⟨U,hU,⟨x,hx⟩,hu⟩
  obtain ⟨E,hE,hp,hr⟩ := hf.exists_large_inverse_image (whole A.X)
  obtain ⟨t,_,ht,ht'⟩ := (whole A.X).isIrreducible.2 _ _ hU hE.isOpen_compl
    ⟨x,mem_univ _,hx⟩ (not_subset.mp hp.not_ge)
  let D := U ∩ Eᶜ
  let S := (f '' D)ᶜ
  have hn : ¬ ((whole B.X) : Set B.X) ⊆ closure S := by
    intro h
    have hD : IsClosed Dᶜ := (hU.inter hE.isOpen_compl).isClosed_compl
    have hsub : ((whole A.X) : Set A.X) ∩ f ⁻¹' S ⊆ Dᶜ :=
      fun a ha hh => ha.2 ⟨a,hh,rfl⟩
    have h' := hf.subset_closed_of_dense_image (whole A.X) (H:=S) (by rw [he]; exact subset_univ _)
      (he.symm ▸ h) hD hsub
    exact h' (mem_univ t) ⟨ht,ht'⟩
  obtain ⟨y,_,hy⟩ := not_subset.mp hn
  refine ⟨(closure S)ᶜ,isClosed_closure.isOpen_compl,⟨y,hy⟩,?_⟩
  rintro Y ⟨v,hv,hv'⟩
  have him : v ∈ f '' D := by
    by_contra h
    exact hv' (subset_closure h)
  obtain ⟨u,⟨hu₁,hu₂⟩,rfl⟩ := him
  letI := A.M.t1
  have hY : hf.imageClosure (point u) ≤ Y := closure_minimal
    (image_subset_iff.mpr (singleton_subset_iff.mpr hv)) Y.isClosed
  obtain ⟨W,hW,_,hi,hw⟩ := hr (point u) Y (le_whole _) (fun h => hu₂ (h rfl)) hY (he.symm ▸ le_whole Y)
  have h := hu W ⟨u,hW rfl,hu₁⟩
  rw [(V.pullback_ranks hf B.smooth _).2,(V.pullback_ranks hf B.smooth _).2,he] at h
  rw [he] at hw
  have ha := V.domain_mono hi
  omega

end ZilberPink.Coordinates.Variation
