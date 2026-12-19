import ZilberPink.PeriodExcessDrops
import ZilberPink.DenseOptima
import ZilberPink.NonDensity

/-!
# Passing from non-density on a smooth piece to a closed exceptional set
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace SmoothPiece

variable {A : ModelObj} {Y : Subvariety A.X} (S : SmoothPiece A Y) {r : ℕ} (V : Variation A.M r)

theorem defect_on_piece (Z : Subvariety S.B.X) :
    (V.pullback S.regular).data.e Z = V.data.e (S.regular.imageClosure Z) := by
  change (V.pullback S.regular).data.a Z - sdim Z =
    V.data.a (S.regular.imageClosure Z) - sdim (S.regular.imageClosure Z)
  rw [(V.pullback_ranks S.regular A.smooth Z).2,S.regular.sdim_imageClosure_eq_of_injOn Z S.embedding.injective.injOn]

theorem source_drops_of_nondense (h : closure (locus (V.pullback S.regular).data.numerical) ≠ univ) :
    ∃ D : Set A.X, IsClosed D ∧ D ⊂ (Y : Set A.X) ∧
      ∀ Z ≤ Y, V.data.e Z < V.data.e Y → (Z : Set A.X) ⊆ D := by
  obtain ⟨U,ho,hn,hh⟩ := (V.pullback S.regular).open_without_source_drop S.B.smooth h
  obtain ⟨T,hT,he⟩ := S.embedding.isInducing.isOpen_iff.mp ho
  let B := S.U ∩ T
  have hv : S.val '' U = B ∩ (Y : Set A.X) := by
    rw [← he,image_preimage_eq_inter_range,S.range_val]
    exact (inter_left_comm ..).trans (inter_assoc ..).symm
  have hY : S.regular.imageClosure (whole S.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (S.val '' univ) = _
    rw [image_univ,S.closure_range]
  let D := (Y : Set A.X) ∩ Bᶜ
  refine ⟨D,Y.isClosed.inter (S.isOpen.inter hT).isClosed_compl,?_ ,fun Z hZ hd x hx => ⟨hZ hx,?_⟩⟩
  · obtain ⟨x,hx,hy⟩ := hv ▸ hn.image S.val
    exact lt_of_le_of_ne inter_subset_left fun h' => (h'.ge hy).2 hx
  intro hB
  obtain ⟨y,hy,rfl⟩ := hv.symm.subset ⟨hB,hZ hx⟩
  have hm := Graph.image_inside S.embedding S.locallyClosed isClosed_univ
  rw [image_univ,S.closure_range] at hm
  obtain ⟨W,_,hw⟩ := hm.ge (show (Z : Set A.X) ∈ _ from
    ⟨⟨Z.isIrreducible,Z.isClosed,hZ⟩,S.val y,hx,mem_range_self y⟩)
  have heW : S.regular.imageClosure W = Z := SetLike.coe_injective hw
  have hy' : y ∈ (W : Set S.B.X) := by
    rw [← Graph.preimage_closure_image S.embedding W.isClosed]
    change S.val y ∈ (S.regular.imageClosure W : Set A.X)
    rwa [heW]
  have ht := hh W ⟨y,hy',hy⟩
  rw [S.defect_on_piece,S.defect_on_piece,hY,heW] at ht
  exact hd.not_ge ht

end SmoothPiece
end
end ZilberPink.Coordinates
