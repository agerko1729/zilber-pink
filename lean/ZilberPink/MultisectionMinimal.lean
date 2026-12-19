import ZilberPink.MultisectionExtension
import ZilberPink.PeriodRationalImageOpen

/-!
# Minimal dominant smooth sources

No proper closed part of the selected source dominates.
We may also require the source to lie entirely in an
affine coordinate chart.
-/

namespace ZilberPink.Coordinates

open Set Topology TopologicalSpace Function
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X}

private theorem minimal_dominant (hd : DenseRange f) :
    ∃ Y : Subvariety A.X, Dense (f '' (Y : Set A.X)) ∧
      ∀ Z : Set A.X, IsClosed Z → Z ⊆ (Y : Set A.X) → Dense (f '' Z) → (Y : Set A.X) ⊆ Z := by
  letI := A.M.noetherian
  let P := fun E : Closeds A.X => Dense (f '' (E : Set A.X))
  have hex : ∃ E, P E := ⟨⟨univ,isClosed_univ⟩,by change Dense (f '' univ); rwa [image_univ]⟩
  obtain ⟨E,hE,hmin⟩ := exists_minimal_of_wellFoundedLT P hex
  have h (Z : Set A.X) (hc : IsClosed Z) (hl : Z ⊆ E) (hd : Dense (f '' Z)) : (E : Set A.X) ⊆ Z :=
    hmin (y := ⟨Z,hc⟩) hd hl
  have he : IsIrreducible (E : Set A.X) := by
    constructor
    · obtain ⟨_,x,hx,_⟩ := (show Dense (f '' (E : Set A.X)) from hE).nonempty
      exact ⟨x,hx⟩
    apply isPreirreducible_iff_isClosed_union_isClosed.mpr
    intro U W hu hw hsub
    let C := (E : Set A.X) ∩ U
    let D := (E : Set A.X) ∩ W
    have hh : (whole B.X : Set B.X) ⊆ closure (f '' C) ∪ closure (f '' D) := by
      rw [← closure_union,← image_union]
      exact fun x _ => closure_mono (image_mono (show (E : Set A.X) ⊆ C ∪ D from
        fun y hy => (hsub hy).imp (fun ht => ⟨hy,ht⟩) (fun ht => ⟨hy,ht⟩))) (hE x)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp (whole B.X).isIrreducible.2 _ _ isClosed_closure
      isClosed_closure hh with h₁ | h₂
    · exact .inl ((h C (E.isClosed.inter hu) inter_subset_left (fun x => h₁ (mem_univ x))).trans inter_subset_right)
    · exact .inr ((h D (E.isClosed.inter hw) inter_subset_left (fun x => h₂ (mem_univ x))).trans inter_subset_right)
  exact ⟨⟨E,he,E.isClosed⟩,hE,h⟩

theorem ModelObj.dense_open {U : Set A.X} (ho : IsOpen U) (hn : U.Nonempty) : Dense U := by
  have h := subset_closure_inter_of_isPreirreducible_of_isOpen (whole A.X).isIrreducible.2 ho
    (show (univ ∩ U).Nonempty by simpa using hn)
  exact fun x => closure_mono inter_subset_right (h (mem_univ x))

theorem ProjectiveModel.RegularInCharts.exists_minimal_dominant (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f) :
    ∃ (C : ModelObj) (g : C.X → A.X) (j : Fin C.n), C.M.RegularInCharts A.M g ∧
      (∀ x, C.M.rep x j ≠ 0) ∧ DenseRange (f ∘ g) ∧
      ∀ S : Set C.X, IsClosed S → Dense ((f ∘ g) '' S) → S = univ := by
  obtain ⟨Y,hY,hmin⟩ := minimal_dominant hd
  obtain ⟨P⟩ := A.exists_smoothPiece Y
  let x := Classical.arbitrary P.B.X
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (P.B.M.nonzero x)
  let U := {y | P.B.M.rep y j ≠ 0}
  have ho : IsOpen U := P.B.M.isOpen_chartDomain j
  letI := P.B.irreducible_openPart ho ⟨x,hj⟩
  let C := P.B.openPart ho
  let g := P.val ∘ (Subtype.val : U → P.B.X)
  have he : IsEmbedding g := P.embedding.comp IsEmbedding.subtypeVal
  have hr : closure (range g) = (Y : Set A.X) := by
    rw [← P.closure_range]
    apply Subset.antisymm (closure_mono (range_comp_subset_range _ _))
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨u,rfl⟩
    exact closure_minimal (show U ⊆ P.val ⁻¹' closure (range g) from fun t ht => subset_closure ⟨⟨t,ht⟩,rfl⟩)
      (isClosed_closure.preimage P.embedding.continuous) (ModelObj.dense_open ho ⟨x,hj⟩ u)
  refine ⟨C,g,j,P.regular.comp (P.B.M.sameCoordinates_restrictOpen ho).regular,fun t => t.property,?_,?_⟩
  · intro y
    refine closure_minimal ?_ isClosed_closure (hY y)
    rintro _ ⟨u,hu,rfl⟩
    rw [← hr] at hu
    exact closure_minimal (show range g ⊆ f ⁻¹' closure (range (f ∘ g)) by
      rintro _ ⟨t,rfl⟩; exact subset_closure (mem_range_self _)) (isClosed_closure.preimage hf.continuous) hu
  intro S hc hs
  have hi : closure (g '' S) ⊆ (Y : Set A.X) := hr ▸ closure_mono (image_subset_range _ _)
  have hn : Dense (f '' closure (g '' S)) := by
    rw [image_comp] at hs
    exact hs.mono (image_mono subset_closure)
  have hu := hmin _ isClosed_closure hi hn
  rw [← hc.closure_eq,he.isInducing.closure_eq_preimage_closure_image]
  exact eq_univ_of_forall fun t => hu (hr ▸ subset_closure (mem_range_self t))

end
end ZilberPink.Coordinates
