import ZilberPink.FrozenOneRank

/-!
# Three projections modulo the flag stabilizer

Joint Lie membership in three blocks is controlled by
membership in the pairs, up to a direction in the
parabolic algebra. This leaves room for dependencies
among the centers of the three groups.
-/

namespace ZilberPink.Coordinates.PairDrop

open Set HodgeSum WeightedVariation PairGain
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V Z : WeightedVariation B.M w) (x : B.X)

private theorem off_restriction {A : Mat U.r} (hA : A ∈ axisLeft U V x) :
    GradeProjection.off U.V.weight U.V.label (U.V.H x x) A ∈ restriction U V x := by
  have hb := (U.V.polarized x x (U.V.covers x)).basis
  have hg := grade_mem_lie U.V.weight U.V.label (U.V.H x x) hb
  have ht := project_first U V x ((mem_left U V x A).mp hA)
  have hm : GradeProjection.bracket (grade U.V.weight U.V.label (U.V.H x x)) A ∈ restriction U V x :=
    ⟨bracket_mem_derivedSpan hg ht,ideal_left U V x _ hg A hA⟩
  exact GradeProjection.off_mem_of_bracket_mem hb (ideal_restriction U V x _ hg) hm

theorem axis_mod_parabolic {A : Mat U.r} (hv : A ∈ axisLeft U V x) (hz : A ∈ axisLeft U Z x) :
    block A (0 : Mat (V.plus Z).r) ∈ (U.plus (V.plus Z)).V.pointLieSpace x ⊔
      parabolicSpace (U.plus (V.plus Z)).V.label ((U.plus (V.plus Z)).V.H x x) := by
  let D := GradeProjection.off U.V.weight U.V.label (U.V.H x x) A
  have hD : D ∈ restriction U (V.plus Z) x := by
    rw [restriction_plus]
    exact ⟨off_restriction U V x hv,off_restriction U Z x hz⟩
  have h := (mem_left U (V.plus Z) x D).mp hD.2
  let F := parabolicSpace (U.plus (V.plus Z)).V.label ((U.plus (V.plus Z)).V.H x x)
  have hp : block (A-D) (0 : Mat (V.plus Z).r) ∈ F :=
    (block_mem_parabolic _ _ _ _ _ _).mpr
      ⟨GradeProjection.sub_off_mem_parabolic _ _ (U.V.polarized x x (U.V.covers x)).basis A,
        (parabolicSpace _ _).zero_mem⟩
  let L := (U.plus (V.plus Z)).V.pointLieSpace x ⊔ F
  have hl := L.add_mem (Submodule.mem_sup_left h) (Submodule.mem_sup_right hp)
  have he := block_sub A D (0:Mat (V.plus Z).r) 0
  rw [sub_self] at he
  have hk : block D (0 : Mat (V.plus Z).r) + block (A-D) 0 = block A 0 := by rw [← he,add_sub_cancel]
  exact hk ▸ hl

private theorem axis_of_same {A C : Mat U.r} {R : Mat V.r}
    (ha : block A R ∈ (U.plus V).V.pointLieSpace x) (hc : block C R ∈ (U.plus V).V.pointLieSpace x) :
    A-C ∈ axisLeft U V x := by
  apply (mem_left U V x (A-C)).mpr
  have h := ((U.plus V).V.pointLieSpace x).sub_mem ha hc
  have he := block_sub A C R R
  rw [sub_self] at he
  exact he ▸ h

theorem triple_block {A : Mat U.r} {R : Mat (V.plus Z).r}
    (h : R ∈ (V.plus Z).V.pointLieSpace x)
    (hl : block A ((projLeft V.r Z.r).l R) ∈ (U.plus V).V.pointLieSpace x)
    (hr : block A ((projRight V.r Z.r).l R) ∈ (U.plus Z).V.pointLieSpace x) :
    block A R ∈ (U.plus (V.plus Z)).V.pointLieSpace x ⊔
      parabolicSpace (U.plus (V.plus Z)).V.label ((U.plus (V.plus Z)).V.H x x) := by
  obtain ⟨C,hC⟩ := lift_right U (V.plus Z) x h
  have hl' := retain_left U (V.plus Z) x (left_chart V Z x) hC
  have hr' := retain_left U (V.plus Z) x (right_chart V Z x) hC
  have ha := axis_mod_parabolic U V Z x (axis_of_same U V x hl hl') (axis_of_same U Z x hr hr')
  let L := (U.plus (V.plus Z)).V.pointLieSpace x ⊔ parabolicSpace (U.plus (V.plus Z)).V.label ((U.plus (V.plus Z)).V.H x x)
  have hh := L.add_mem ha (Submodule.mem_sup_left hC)
  have he := block_sub A C R R
  rw [sub_self] at he
  have hk : block (A-C) (0 : Mat (V.plus Z).r) + block C R = block A R := by rw [← he,sub_add_cancel]
  exact hk ▸ hh

end
end ZilberPink.Coordinates.PairDrop
