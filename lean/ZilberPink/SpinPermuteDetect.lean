import ZilberPink.SpinPermuteTests
import ZilberPink.SpinPermuteRay
import ZilberPink.SpinPermuteConic
import ZilberPink.SpinDimensionModel

/-!
# Scalar detection of orbit rank in ternary blocks

For each rank-zero factor use incidence with its own fixed central
flag. For a matched pair use a single similarity found at the center.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Set Function Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} {W : Variation A.M r} {x : A.X}

open ScalarIncidence
variable {ι : Type} [Fintype ι] {F : A.X → ι → Frame} {P : ι → MTQuotient r 3}

private theorem chart_rank {y : A.X} (hw : W.weight = 0) (hy : y ∈ W.patch x)
    (h : Polarized 0 W.label (W.Q x) (W.H x y)) : Joint.rank h = W.pointOrbitRank y := by
  rw [W.chart_orbitRank hy]
  simp only [Joint.rank,Joint.L,Variation.chartLieSpace,hw]

private def incidence (F : A.X → ι → Frame) (x : A.X) : ι ⊕ (ι × ι) → A.X → Prop
  | .inl i, y => (F x i).rank = 0 → (F y i).rank = 0
  | .inr (i,j), y => i ≠ j ∧ (F x i).Matches (F x j) → (F y i).Matches (F y j)

private theorem constant_high (F : Frame) : Nonempty (HighGerm A (fun _ => F) x) := by
  obtain ⟨v,hv,hn⟩ := Joint.exists_high F.polarized F.shape
  obtain ⟨B⟩ := A.smooth.2.exists_local_plot x
  refine ⟨fun _ => v,ProjectiveModel.GermAnalytic.of_plot B analyticAt_const,?_,?_⟩
  · exact (A.M.eventually_point_iff x (fun _ => v ≠ 0 ∧ v ∈ piece F.label F.H 1)).mp (Eventually.of_forall fun _ => ⟨hn,hv⟩)
  exact (A.M.eventually_point_iff x _).mp (Eventually.of_forall fun _ => rfl)

theorem detects_of_splittings (hw : W.weight = 0) (hd : W.data.a (whole A.X) = Fintype.card ι)
    (h : A.M.Near x (fun y => Splits (F y) P W.label (W.H x y) ∧ ∀ j, (F y j).Q = (F x j).Q)) :
    DetectsAt (B:=A) W x := by
  have hg (i) : Nonempty (HighGerm A (fun y => F y i) x) := by
    obtain ⟨v,hv,ht⟩ := highest_germ (A:=A) (W:=W) (h.mono fun _ hy => hy.1) i
    exact ⟨v,hv,ht,h.mono fun _ hy => hy.2 i⟩
  have hk := h.and (W.openPatch x x (W.covers x))
  have hm : A.M.Near x (fun y => W.pointOrbitRank y = W.data.a (whole A.X) →
      ∀ i, (F y i).rank = 1 ∧ ∀ j, i ≠ j → ¬(F y i).Matches (F y j)) := by
    refine hk.mono fun y hy he => ?_
    have hp := hw ▸ W.polarized x y hy.2
    exact (hy.1.1.full_iff hp).mp ((chart_rank (A:=A) hw hy.2 hp).trans (he.trans hd))
  apply detects_of_tests (Q:=incidence (A:=A) F x)
  · rintro (i|⟨i,j⟩)
    · apply Test.imp
      intro hi
      obtain ⟨g,hg',hz,he⟩ := (hg i).some.exists_equation (constant_high (A:=A) (x:=x) (F x i)).some
        (F x i).matches_self
      refine Test.of_drop hg' hz (he.mono fun _ hy h' => (hy h').rank_eq.trans hi) ?_
      exact hm.mono fun _ hy h' he => zero_ne_one (h'.symm.trans (hy he i).1)
    apply Test.imp
    rintro ⟨hi,hj⟩
    obtain ⟨g,hg',hz,he⟩ := (hg i).some.exists_equation (hg j).some hj
    exact Test.of_drop hg' hz he (hm.mono fun _ hy h' he => (hy he i).2 j hi h')
  refine hk.mono fun y hy he => ?_
  have hb := hw ▸ W.polarized x x (W.covers x)
  have hc := hw ▸ W.polarized x y hy.2
  rw [←chart_rank (A:=A) hw hy.2 hc,←chart_rank (A:=A) hw (W.covers x) hb]
  exact h.self.1.compare hb hy.1.1 hc (fun i => he (.inl i)) fun i j hij _ _ hh => he (.inr (i,j)) ⟨hij,hh⟩

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
