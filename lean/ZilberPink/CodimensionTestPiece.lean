import ZilberPink.CodimensionTestSlice
import ZilberPink.PeriodExcessPiece
import ZilberPink.ShortPowerInput
import ZilberPink.PeriodSlicePieces

/-!
# Affine charts on the smooth part of an irreducible input
-/

namespace ZilberPink.Coordinates.CodimensionTest

open Function Set Filter GenericSlice
open scoped Topology
noncomputable section

variable {A : ModelObj} {Y : Subvariety A.X} {r d : ℕ}

def chartCoord (A : ModelObj) (i j : Fin A.n) (x : A.X) : Line :=
  AffineLine.of (A.M.chart j x i) (by simp)

theorem regular_coord {j : Fin A.n} (h : ∀ x, A.M.rep x j ≠ 0) (i : Fin A.n) :
    A.M.RegularInCharts (AffineLine.model ∅) (chartCoord A i j) := by
  intro x
  refine ⟨univ,j,0,![1,MvPolynomial.X i],fun _ => 1,isOpen_univ,mem_univ _,fun y _ => ⟨h y,one_ne_zero,?_⟩⟩
  rw [AffineLine.chart_zero]
  intro k
  fin_cases k
  · simp
  · change MvPolynomial.eval (A.M.chart j y) 1 ≠ 0 ∧ A.M.chart j y i = MvPolynomial.eval (A.M.chart j y)
      (MvPolynomial.X i) / MvPolynomial.eval (A.M.chart j y) 1
    simp

theorem chart_separates {j : Fin A.n} (h : ∀ x, A.M.rep x j ≠ 0) (x y : A.X)
    (he : ∀ i, chartCoord A i j x = chartCoord A i j y) : x = y :=
  A.M.eq_of_chart_eq (h x) (h y) (funext fun i => congrArg AffineLine.coord (he i))

theorem affine_piece (A : ModelObj) (Y : Subvariety A.X) :
    ∃ (P : SmoothPiece A Y) (j : Fin P.B.n), ∀ x, P.B.M.rep x j ≠ 0 := by
  let U := A.M.goodCoordinates Y (Order.height Y).toNat
  obtain ⟨x,hx,hx'⟩ := A.M.exists_goodCoordinates Y
  obtain ⟨j,hj⟩ : ∃ j, A.M.rep x j ≠ 0 := by
    by_contra! h
    exact A.M.nonzero x (funext h)
  let V := U ∩ {x | A.M.rep x j ≠ 0}
  have ho : IsOpen V := (A.M.isOpen_goodCoordinates _ _).inter (A.M.isOpen_chartDomain j)
  have he : (V ∩ (Y : Set A.X)).Nonempty := ⟨x,⟨hx,hj⟩,hx'⟩
  haveI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open ho he)
  let B : ModelObj := ⟨_,A.n,A.M.onOpenClosed ho Y.isClosed,
    (A.M.smooth_on_goodCoordinates ho (fun _ h => h.1.1)).smooth⟩
  let P : SmoothPiece A Y := ⟨B,Subtype.val,(A.M.sameCoordinates_onOpenClosed ho Y.isClosed).regular,
    Topology.IsEmbedding.subtypeVal,V,ho,Subtype.range_val⟩
  exact ⟨P,j,fun t => t.property.1.2⟩

variable (P : SmoothPiece A Y) (V : Variation A.M r)

theorem dim_piece (Z : Subvariety P.B.X) : sdim (P.regular.imageClosure Z) = sdim Z :=
  P.regular.sdim_imageClosure_eq_of_injOn Z P.embedding.injective.injOn

theorem restrict_bound (Z : Subvariety P.B.X) (h : Bound V d (P.regular.imageClosure Z)) :
    Bound (V.pullback P.regular) d Z := by
  obtain ⟨D,hD,hn,hs⟩ := h
  refine ⟨P.val ⁻¹' D,hD.preimage P.regular.continuous,fun h => hn (closure_minimal (image_subset_iff.mpr h) hD),?_⟩
  intro W hW hd he x hx
  rw [P.defect_on_piece,P.defect_on_piece] at he
  exact hs (P.regular.imageClosure W) (closure_mono (image_mono hW)) (by rwa [dim_piece,dim_piece]) he
    (subset_closure ⟨x,hx,rfl⟩)

theorem extend_bound (h : Bound (V.pullback P.regular) d (whole P.B.X)) : Bound V d Y := by
  obtain ⟨D,hD,hn,hb⟩ := h
  obtain ⟨T,hT,he⟩ := P.embedding.isInducing.isOpen_iff.mp hD.isOpen_compl
  let B := P.U ∩ T
  have hv : P.val '' Dᶜ = B ∩ (Y : Set A.X) := by
    rw [←he,image_preimage_eq_inter_range,P.range_val]
    exact (inter_left_comm ..).trans (inter_assoc ..).symm
  refine ⟨Bᶜ,(P.isOpen.inter hT).isClosed_compl,?_,fun Z hZ hd he x hx hB => ?_⟩
  · obtain ⟨x,_,hx⟩ := not_subset.mp hn
    have hh := hv.subset (mem_image_of_mem _ hx)
    exact fun h => h hh.2 hh.1
  obtain ⟨y,hy,rfl⟩ := hv.symm.subset ⟨hB,hZ hx⟩
  have hm := Graph.image_inside P.embedding P.locallyClosed isClosed_univ
  rw [image_univ,P.closure_range] at hm
  obtain ⟨W,_,hw⟩ := hm.ge (show (Z : Set A.X) ∈ _ from
    ⟨⟨Z.isIrreducible,Z.isClosed,hZ⟩,P.val y,hx,mem_range_self y⟩)
  have heW : P.regular.imageClosure W = Z := SetLike.coe_injective hw
  have hy' : y ∈ (W : Set P.B.X) := by
    rw [←Graph.preimage_closure_image P.embedding W.isClosed]
    change P.val y ∈ (P.regular.imageClosure W : Set A.X)
    rwa [heW]
  have h₁ : sdim (whole P.B.X) ≤ sdim W + d := by rwa [P.dimension_of_whole,←dim_piece P W,heW]
  have h₂ : (V.pullback P.regular).data.e W < (V.pullback P.regular).data.e (whole P.B.X) := by
    rwa [P.defect_on_piece,P.defect_on_piece,heW,P.image_of_whole]
  exact hy (hb W (le_whole _) h₁ h₂ hy')

end
end ZilberPink.Coordinates.CodimensionTest
