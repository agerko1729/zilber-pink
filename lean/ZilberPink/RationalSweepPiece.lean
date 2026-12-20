import ZilberPink.RationalSweepBound
import ZilberPink.PeriodSlicePieces

/-!
# Arithmetic drops on a smooth open of an arbitrary input
-/

namespace ZilberPink.Coordinates.RationalSweep

open Set
noncomputable section
variable {A : ModelObj} {Y Z : Subvariety A.X} (P : SmoothPiece A Y)

theorem exists_lift (hz : Z ≤ Y) (hm : ((Z : Set A.X) ∩ range P.val).Nonempty) :
    ∃ R : Subvariety P.B.X, (R : Set P.B.X) = P.val ⁻¹' Z ∧ P.regular.imageClosure R = Z := by
  have he := Graph.closure_restrict P.locallyClosed ⟨Z.isIrreducible,Z.isClosed,P.closure_range.symm ▸ hz⟩ hm
  have hp := Graph.irreducible_of_image P.embedding (isIrreducible_iff_closure.mp (he.symm ▸ Z.isIrreducible))
  exact ⟨⟨_,hp,Z.isClosed.preimage P.regular.continuous⟩,rfl,SetLike.coe_injective he⟩

variable {r k : ℕ} (V : Variation A.M r) (hs : P.B.M.StableOverAlgebraics) (ha : A.M.StableOverAlgebraics)

theorem of_piece (he : ∀ σ x, P.val (hs.act σ x) = ha.act σ (P.val x))
    (h : Bound (V.pullback P.regular) (whole P.B.X) k) : Bound V Y k := by
  obtain ⟨D,hD,hn,hsub⟩ := h
  have heq (Z : Subvariety P.B.X) : (V.pullback P.regular).data.e Z = V.data.e (P.regular.imageClosure Z) := by
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim,
      (V.pullback_ranks P.regular A.smooth Z).2,P.regular.sdim_imageClosure_eq_of_injOn Z P.embedding.injective.injOn]
  refine ⟨P.Uᶜ ∪ closure (P.val '' D),P.isOpen.isClosed_compl.union isClosed_closure,?_,?_⟩
  · obtain ⟨x,_,hx⟩ := not_subset.mp hn
    have hy := P.range_val.subset (mem_range_self x)
    intro hh
    rcases hh hy.2 with hc | hc
    · exact hc hy.1
    exact hx ((Graph.preimage_closure_image P.embedding hD).subset hc)
  intro Z hz hd hZ ht x hx
  by_cases hu : x ∈ P.U
  swap
  · exact Or.inl hu
  obtain ⟨t,rfl⟩ := P.range_val.symm.subset ⟨hu,hz hx⟩
  obtain ⟨R,hr,hR⟩ := exists_lift P hz ⟨_,hx,mem_range_self _⟩
  have hr' : Chow.DefinedOverAlgebraics P.B.M.chow (R : Set P.B.X) := by
    apply hs.defined_of_mapsTo R.isClosed
    rw [hr]
    intro σ y hy
    change P.val (hs.act σ y) ∈ (Z : Set A.X)
    rw [he]
    exact (ha.image_eq_of_definedOverAlgebraics hZ σ).subset ⟨P.val y,hy,rfl⟩
  have hd' : sdim R ≤ (k:ℤ) := by
    rw [← P.regular.sdim_imageClosure_eq_of_injOn R P.embedding.injective.injOn,hR]
    exact hd
  refine Or.inr (subset_closure ⟨t,hsub R (le_whole _) hd' hr' ?_ (hr.symm.subset hx),rfl⟩)
  rwa [heq,heq,hR,P.image_of_whole]

end
end ZilberPink.Coordinates.RationalSweep
