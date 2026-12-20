import ZilberPink.PairGainProjection
import ZilberPink.PairGainWeil
import ZilberPink.NormalizingDirections

/-!
# Comparing two independent axes using the derived algebra

In a triple of Hodge structures, a tangent on the third
factor independent of the second may lift with a nonzero
first component. Bracketing reduces this component to the
derived algebra. If the two restrictions of the axis ideal
there agree, the first component can then be removed.
-/

namespace ZilberPink.Coordinates.PairGain

open Set HodgeSum WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V Z : WeightedVariation B.M w) (x : B.X)

def restriction : Submodule ℂ (Mat U.r) := derivedSpan (U.V.markedGroup x x) ⊓ axisLeft U V x

theorem finite_range_restriction : (range (fun V : WeightedVariation B.M w => restriction U V x)).Finite := by
  refine (finite_point_ideals (U.V.polarized x x (U.V.covers x))).subset ?_
  rintro _ ⟨V,rfl⟩
  exact ⟨axisLeft U V x,ideal_left U V x,rfl⟩

theorem bracket_axis (hr : restriction U V x ≤ restriction U Z x) {T : Mat Z.r} (ht : T ∈ V.axis Z x)
    {S : Mat Z.r} (hs : S ∈ Z.V.pointLieSpace x) : S*T-T*S ∈ U.axis Z x := by
  obtain ⟨A,hA⟩ := lift_right U (V.plus Z) x ((V.mem_axis Z x T).mp ht)
  have hv : block A 0 ∈ (U.plus V).V.pointLieSpace x :=
    (congrArg (fun F => block A F ∈ (U.plus V).V.pointLieSpace x)
      ((projLeft V.r Z.r).l_eq (project_left 0 T))).mp (retain_left U (V.plus Z) x (left_chart V Z x) hA)
  have hz : block A T ∈ (U.plus Z).V.pointLieSpace x :=
    (congrArg (fun F => block A F ∈ (U.plus Z).V.pointLieSpace x)
      ((projRight V.r Z.r).l_eq (project_right 0 T))).mp (retain_left U (V.plus Z) x (right_chart V Z x) hA)
  obtain ⟨C,hC⟩ := lift_right U Z x hs
  have h₁ := project_first U V x hv
  have h₂ := project_first U Z x hC
  have hj : C*A-A*C ∈ restriction U V x := ⟨bracket_mem_derivedSpan h₂ h₁,ideal_left U V x C h₂ A ((mem_left U V x A).mpr hv)⟩
  have hi := (mem_left U Z x _).mp (hr hj).2
  have hh := ((U.plus Z).V.pointLieSpace x).sub_mem (bracket_pair U Z x hC hz) hi
  have he : block (C*A-A*C) (S*T-T*S) - block (C*A-A*C) 0 = block 0 (S*T-T*S) := by
    rw [block_sub,sub_self,sub_zero]
  rw [mem_axis,← he]
  exact hh

theorem axis_rank_le (hr : restriction U V x ≤ restriction U Z x) :
    Filtered.rank (parabolicSpace Z.V.label (Z.V.H x x)) (V.axis Z x) ≤
      Filtered.rank (parabolicSpace Z.V.label (Z.V.H x x)) (U.axis Z x) := by
  let F := parabolicSpace Z.V.label (Z.V.H x x)
  have hb := (Z.V.polarized x x (Z.V.covers x)).basis
  have hg := grade_mem_lie Z.V.weight Z.V.label (Z.V.H x x) hb
  have he : V.axis Z x ≤ U.axis Z x ⊔ F := by
    intro T hT
    have hm := bracket_axis U V Z x hr hT hg
    have hk := GradeProjection.off_mem_of_bracket_mem hb (ideal_right U Z x _ hg) hm
    have hf := GradeProjection.sub_off_mem_parabolic Z.V.weight Z.V.label hb T
    exact Submodule.mem_sup.mpr ⟨_,hk,_,hf,add_sub_cancel _ _⟩
  have hh := Submodule.finrank_mono (sup_le he (show F ≤ U.axis Z x ⊔ F from le_sup_right))
  have hV := Submodule.finrank_sup_add_finrank_inf_eq (V.axis Z x) F
  have hU := Submodule.finrank_sup_add_finrank_inf_eq (U.axis Z x) F
  change Filtered.rank F _ ≤ Filtered.rank F _
  unfold Filtered.rank
  omega

end
end ZilberPink.Coordinates.PairGain
