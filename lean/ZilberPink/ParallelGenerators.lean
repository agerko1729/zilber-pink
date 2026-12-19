import ZilberPink.AACCover
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# A bound for the number of monoid generators on a finite cover
-/

namespace ZilberPink.PathCover

open Set
open scoped Pointwise
noncomputable section

variable {G : Type*} [Group G] [Group.FG G]

theorem alphabet_rank : ∃ S : Set G, S.Finite ∧ Submonoid.closure S = ⊤ ∧ S.ncard ≤ 2 * Group.rank G := by
  obtain ⟨T,hn,hg⟩ := Group.rank_spec G
  let R := (T : Set G)
  have hR : R.Finite := T.finite_toSet
  have hR' : R⁻¹.Finite := by rw [← Set.image_inv_eq_inv]; exact hR.image _
  refine ⟨R ∪ R⁻¹,hR.union hR',?_,?_⟩
  · rw [← Subgroup.closure_toSubmonoid,hg]
    rfl
  have h : R⁻¹.ncard ≤ R.ncard := by rw [← Set.image_inv_eq_inv]; exact Set.ncard_image_le hR
  have he : R.ncard = Group.rank G := by simpa only [R,Set.ncard_coe_finset] using hn
  exact (Set.ncard_union_le _ _).trans (by omega)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {π : Y → X}
    (h : IsCoveringMap π) (y : Y)

theorem index_le_fiber (hf : (π ⁻¹' {π y}).Finite) :
    (FundamentalGroup.map ⟨π,h.continuous⟩ y).range.index ≤ (π ⁻¹' {π y}).ncard := by
  letI : Finite ↥(π ⁻¹' {π y}) := hf.to_subtype
  letI := fiberAction h y
  rw [range_stabilizer h y]
  change (MulAction.stabilizer (FundamentalGroup X (π y)) (⟨y,rfl⟩ : π ⁻¹' {π y})).index ≤ _
  rw [MulAction.index_stabilizer]
  exact (Set.ncard_le_ncard (subset_univ _) (toFinite _)).trans_eq (Set.ncard_univ _)

include h in
theorem alphabet_of_finite_cover (hf : (π ⁻¹' {π y}).Finite) [Group.FG (FundamentalGroup X (π y))] :
    ∃ S : Set (FundamentalGroup Y y), S.Finite ∧ Submonoid.closure S = ⊤ ∧
      S.ncard ≤ 2 * ((π ⁻¹' {π y}).ncard * Group.rank (FundamentalGroup X (π y))) := by
  let f := FundamentalGroup.map ⟨π,h.continuous⟩ y
  haveI : Group.FG (FundamentalGroup Y y) := fg_of_finite_cover h y hf
  haveI : f.range.FiniteIndex := finite_index_of_finite_fiber h y hf
  have hi : Function.Injective f := h.injective_path_homotopic_map y y
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ he => hi (congrArg Subtype.val he), f.rangeRestrict_surjective⟩
  have h₁ := Group.rank_congr e
  have h₂ := Subgroup.rank_le_index_mul_rank f.range
  obtain ⟨S,hS,he,hn⟩ := alphabet_rank (G:=FundamentalGroup Y y)
  exact ⟨S,hS,he,hn.trans (Nat.mul_le_mul_left 2 (h₁.le.trans (h₂.trans
    (Nat.mul_le_mul_right _ (index_le_fiber h y hf)))))⟩

end
end ZilberPink.PathCover
