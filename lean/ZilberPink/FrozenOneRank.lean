import ZilberPink.FrozenOneJoint

/-!
# The filtered rank carried by the derived axis ideal
-/

namespace ZilberPink.Coordinates.PairGain

open Set HodgeSum WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) (x : B.X)

theorem rank_axisLeft :
    (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x =
      Filtered.rank (parabolicSpace U.V.label (U.V.H x x)) (axisLeft U V x) := by
  let W := (U.plus V).V
  let F := parabolicSpace W.label (W.H x x)
  let D := parabolicSpace U.V.label (U.V.H x x)
  let R := (projLeft U.r V.r).l
  let K := W.pointLieSpace x ⊓ (projRight U.r V.r).l.ker
  have he (T : Mat (U.r + V.r)) (ht : T ∈ K) : T ∈ F ↔ R T ∈ D := by
    have hb := U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x ht.1
    rw [show (projRight U.r V.r).l T = 0 from ht.2] at hb
    refine (iff_of_eq (congrArg (· ∈ F) hb)).trans ?_
    exact (block_mem_parabolic _ _ _ _ _ _).trans ⟨And.left,fun h => ⟨h,(parabolicSpace _ _).zero_mem⟩⟩
  have hi : Filtered.Strict R F D K := by
    apply le_antisymm
    · rintro _ ⟨T,⟨ht,hf⟩,rfl⟩
      exact ⟨⟨_,ht,rfl⟩,(he T ht).mp hf⟩
    rintro _ ⟨⟨T,ht,rfl⟩,hf⟩
    exact ⟨_,⟨ht,(he T ht).mpr hf⟩,rfl⟩
  have hr := ((right_chart U V x).projection (U.weight.trans V.weight.symm)).increment (W.covers x)
  exact hr.trans (hi.rank_eq_image (by rintro T ⟨ht,h₀⟩;exact (he T ht).mpr ((show R T = 0 from h₀).symm ▸ D.zero_mem)))

theorem rank_restriction :
    (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x =
      Filtered.rank (parabolicSpace U.V.label (U.V.H x x)) (restriction U V x) := by
  rw [rank_axisLeft]
  apply le_antisymm _ (Filtered.rank_mono _ inf_le_right)
  let F := parabolicSpace U.V.label (U.V.H x x)
  have hb := (U.V.polarized x x (U.V.covers x)).basis
  have hg := grade_mem_lie U.V.weight U.V.label (U.V.H x x) hb
  have he : axisLeft U V x ≤ restriction U V x ⊔ F := by
    intro T hT
    have ht := project_first U V x ((mem_left U V x T).mp hT)
    have hm : GradeProjection.bracket (grade U.V.weight U.V.label (U.V.H x x)) T ∈ restriction U V x :=
      ⟨bracket_mem_derivedSpan hg ht,ideal_left U V x _ hg T hT⟩
    have hk := GradeProjection.off_mem_of_bracket_mem hb (ideal_restriction U V x _ hg) hm
    have hf := GradeProjection.sub_off_mem_parabolic U.V.weight U.V.label hb T
    exact Submodule.mem_sup.mpr ⟨_,hk,_,hf,add_sub_cancel _ _⟩
  have hh := Submodule.finrank_mono (sup_le he (show F ≤ restriction U V x ⊔ F from le_sup_right))
  have hV := Submodule.finrank_sup_add_finrank_inf_eq (axisLeft U V x) F
  have hU := Submodule.finrank_sup_add_finrank_inf_eq (restriction U V x) F
  change Filtered.rank F (axisLeft U V x) ≤ Filtered.rank F (restriction U V x)
  unfold Filtered.rank
  omega

end
end ZilberPink.Coordinates.PairGain
