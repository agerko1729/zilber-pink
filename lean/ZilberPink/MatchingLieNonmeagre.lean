import ZilberPink.PointRealizationOpen

/-!
# Matching on a smooth dominant correspondence

This equivalence concerns a fixed pair of systems of the
same weight and places no condition on their monodromy.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Function Set

variable {A B : ModelObj} {w : ℤ} (V : WeightedVariation A.M w) (W : WeightedVariation B.M w)

theorem nonmeagre_matches_iff_correspondence :
    ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W) ↔
    ∃ (C : ModelObj) (f : C.X → A.X) (g : C.X → B.X),
      C.M.RegularInCharts A.M f ∧ C.M.RegularInCharts B.M g ∧ DenseRange f ∧
      ∀ t, V.OrbitMatch W (f t) (g t) := by
  constructor
  · intro hn
    let D := A.product B
    let f : D.X → A.X := ProjectiveModel.Product.fst
    let g : D.X → B.X := ProjectiveModel.Product.snd
    have hf : D.M.RegularInCharts A.M f := A.M.regular_fst B.M
    have hg : D.M.RegularInCharts B.M g := A.M.regular_snd B.M
    let R := pullback hf V
    let S := pullback hg W
    have hQ : (V.externalPair W).V.LocalHodgeRepresentation S.V :=
      (R.V.directSum_quotient_right S.V (R.weight.trans S.weight.symm)).representation
    obtain ⟨Y,hY,he,hd⟩ := hQ.exists_dominant_orbit_eq (B := D) hf (by
      intro hm
      apply hn
      apply hm.mono
      rintro v ⟨y,hy⟩
      exact ⟨⟨A.M.value v,y⟩,hy,rfl⟩)
    obtain ⟨P⟩ := D.exists_smoothPiece Y
    have hr : DenseRange (f ∘ P.val) := by
      have hh : f '' (Y : Set D.X) ⊆ closure (range (f ∘ P.val)) := by
        rw [← P.closure_range,range_comp]
        exact image_closure_subset_closure_image hf.continuous
      intro x
      apply closure_minimal hh isClosed_closure
      change x ∈ (hf.imageClosure Y : Set A.X)
      rw [hd]
      exact mem_univ x
    refine ⟨P.B,f ∘ P.val,g ∘ P.val,hf.comp P.regular,hg.comp P.regular,hr,fun t => ?_⟩
    have ht : P.val t ∈ (Y : Set D.X) := by
      rw [← P.closure_range]
      exact subset_closure (mem_range_self t)
    exact (hQ.orbit_eq_iff_special (B := D) (P.val t)).mpr ⟨Y,hY,ht,he⟩
  rintro ⟨C,f,g,hf,_,hd,hm⟩
  apply (V.nonmeagre_matches_iff_open W).mpr
  obtain ⟨U,hU,hne,hs⟩ := hf.exists_open_in_image (whole C.X)
  rw [hf.imageClosure_whole hd,show (whole A.X : Set A.X) = univ from rfl,univ_inter] at hne hs
  refine ⟨U,hU,hne,fun x hx => ?_⟩
  obtain ⟨t,_,rfl⟩ := hs hx
  exact ⟨g t,hm t⟩

end ZilberPink.Coordinates.WeightedVariation
