import ZilberPink.SpinDimensionCriterion
import ZilberPink.EllipticFactorGrade

/-! Each ternary grading has at most one commuting skew direction. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Module Function Set WeightedVariation HodgeSum
noncomputable section

variable {ι : Type} [Fintype ι] {r : ℕ} {a : Fin r → ℤ} {Q : Square r ℚ} {B : Mat r}
    {F : ι → Frame} {P : ι → MTQuotient r 3} (h : Splits F P a B) (hB : Polarized 0 a Q B)

include h in
theorem Splits.dimension_eq : r = Fintype.card ι * 3 := by
  have hi (i : ι) : ((P i).sectionMap * (P i).q).trace = (3 : ℂ) := by
    rw [Matrix.trace_mul_comm,(P i).right_inv,Matrix.trace_one,Fintype.card_fin]
    rfl
  have he := congrArg Matrix.trace h.total
  simp only [Matrix.trace_sum,hi,Matrix.trace_one,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at he
  exact_mod_cast he.symm

include h in
theorem Splits.centralizer_bound :
    finrank ℂ ↥(Joint.L hB ⊓ (GradeProjection.bracket (grade 0 a B)).ker) ≤ Fintype.card ι := by
  let Z := fun i => (P i).sectionMap * grade 0 (F i).label (F i).H * (P i).q
  let S := Submodule.span ℂ (range Z)
  have hk : Joint.L hB ⊓ (GradeProjection.bracket (grade 0 a B)).ker ≤ S := by
    rintro X ⟨hx,hg⟩
    change grade 0 a B * X - X * grade 0 a B = 0 at hg
    rw [←one_mul X,←h.total,Finset.sum_mul]
    apply S.sum_mem
    intro i _
    have hc : (P i).Compatible 0 a B (F i).label (F i).H := h.proj i
    have hd := hc.respects_lie hB.basis hx
    have ha := hc.respects_lie hB.basis (grade_mem_lie 0 a B hB.basis)
    have hl := hc.maps_lie hB.basis (F i).polarized.basis hx
    have ht := congrArg (P i).l hg
    rw [map_sub,map_zero,(P i).l_mul ha,(P i).l_mul hd,hc.l_grade] at ht
    obtain ⟨c,he⟩ := Rotation.skew_grade_multiple (F i).polarized (F i).shape
      (Joint.lie_skew (F i).polarized hl) ht
    rw [Matrix.mul_assoc,hd,←Matrix.mul_assoc,he,Matrix.mul_smul,Matrix.smul_mul]
    exact S.smul_mem _ (Submodule.subset_span (mem_range_self i))
  exact (Submodule.finrank_mono hk).trans (finrank_range_le_card (R:=ℂ) Z)

include h in
theorem Splits.finrank_le : (finrank ℂ (Joint.L hB) : ℤ) ≤ 2 * Joint.rank hB + Fintype.card ι := by
  let g := GradeProjection.bracket (grade 0 a B)
  have he : (finrank ℂ ((Joint.L hB).map g) : ℤ) = 2 * Joint.rank hB :=
    grading_orbit_rank _ hB (torus_le_pointGroup _ _ _)
  have hh := Filtered.map_add_kernel g (Joint.L hB)
  have hd : finrank ℂ ↥(Joint.L hB ⊓ g.ker) ≤ Fintype.card ι := h.centralizer_bound hB
  omega

include h in
theorem Splits.full_of_finrank (hr : r ≤ finrank ℂ (Joint.L hB)) : Joint.rank hB = Fintype.card ι := by
  have he := h.dimension_eq
  have hh := h.finrank_le hB
  have hl := h.rank_le hB
  omega

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
