import ZilberPink.AlgebraicLocalProjective
import ZilberPink.AlgebraicLocalProjection
import ZilberPink.ModelRegularGerm

/-!
# Regular local rings give regular holomorphic germs
-/

namespace ZilberPink.Coordinates.ProjectiveModel
open Set Filter ComplexGerms
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    (Y : Subvariety X) {x : X} (hx : x ∈ (Y : Set X)) {j : Fin n} (hj : M.rep x j ≠ 0)

theorem affinePiece_onSubvariety [IrreducibleSpace (Y : Set X)] (j : Fin n) :
    (M.onSubvariety Y).affinePiece j (whole (Y : Set X)) = M.affinePiece j Y := by
  ext p
  exact ⟨fun ⟨y,_,h,he⟩ => ⟨y.val,y.property,h,he⟩,
    fun ⟨y,hy,h,he⟩ => ⟨⟨y,hy⟩,mem_univ _,h,he⟩⟩

include hx hj in
theorem dimension_of_regularAt {k : ℕ} (h : RegularAt (M.affinePiece j Y) (M.chart j x) k) :
    k = (Order.height Y).toNat := by
  letI := Subtype.irreducibleSpace Y.isIrreducible
  let A := M.onSubvariety Y
  let y : (Y : Set X) := ⟨x,hx⟩
  rw [← M.affinePiece_onSubvariety Y j] at h
  obtain ⟨P⟩ := A.immersedPlot_of_regularAt (x := y) hj h
  rw [A.immersedPlot_dimension P,M.height_whole_subvariety Y]

theorem regularAt_of_regularLocalRing (h : IsRegularLocalRing (M.localRing Y hx hj)) :
    RegularAt (M.affinePiece j Y) (M.chart j x) (Order.height Y).toNat := by
  letI := Subtype.irreducibleSpace Y.isIrreducible
  let Z := whole (Y : Set X)
  let P := M.chartPrime j Y ⟨x,hx,hj⟩
  have hp : M.affinePiece j Y ⊆ PrimeChart.locus P := M.affinePiece_subset j Y _
  have hw : M.chart j x ∈ PrimeChart.locus P := hp ⟨x,hx,hj,rfl⟩
  have hd : ringKrullDim (PrimeChart.Local P hw) = (Order.height Z).toNat := by
    change ringKrullDim (M.localRing Y hx hj) = _
    rw [M.localRing_krullDim,show Order.height Z = _ from M.height_whole_subvariety Y]
    exact congrArg (fun d : ℕ∞ => (d : WithBot ℕ∞)) (ENat.coe_toNat (M.height_lt_top Y).ne).symm
  obtain ⟨g,hg⟩ := (PrimeChart.regular_iff_generators P hw hd).mp h
  obtain ⟨π,U,hU,hi⟩ := hg.exists_projection
  let A := M.onSubvariety Y
  let y : (Y : Set X) := ⟨x,hx⟩
  have hh : y ∈ A.regularProjection j π := by
    refine ⟨hj,U,hU,?_⟩
    rw [M.affinePiece_onSubvariety Y j]
    exact hi.mono (inter_subset_inter_left _ hp)
  obtain ⟨L⟩ := A.immersedPlot_of_regularProjection hh
  rw [← M.affinePiece_onSubvariety Y j,← M.height_whole_subvariety Y]
  exact A.regularAt_of_immersedPlot L hj

end
end ZilberPink.Coordinates.ProjectiveModel
