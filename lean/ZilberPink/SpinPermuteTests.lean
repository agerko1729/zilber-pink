import ZilberPink.SpinPermuteCriterion

/-! Finitely many scalar incidences, each forcing a drop, can be tested simultaneously. -/

namespace ZilberPink.Coordinates.ScalarIncidence

open Set Function Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} {W : Variation A.M r} {x : A.X}

def Test (W : Variation A.M r) (x : A.X) (Q : A.X → Prop) : Prop :=
  ∃ f : A.X → ℂ, A.M.GermAnalytic f x ∧ f x = 0 ∧
    (A.M.Near x (fun y => f y = 0) ∨ A.M.Near x (fun y => f y = 0 → W.dimPointLie y ≠ W.data.g (whole A.X))) ∧
    A.M.Near x (fun y => f y = 0 → Q y)

theorem Test.of_drop {Q : A.X → Prop} {f : A.X → ℂ} (ha : A.M.GermAnalytic f x) (hz : f x = 0)
    (he : A.M.Near x (fun y => f y = 0 → Q y))
    (hd : A.M.Near x (fun y => Q y → W.pointOrbitRank y ≠ W.data.a (whole A.X))) :
    Test (A:=A) W x Q := by
  refine ⟨f,ha,hz,.inr ((he.and hd).mono fun y hy hn h => ?_),he⟩
  exact hy.2 (hy.1 hn) (W.orbit_of_max_group_smooth A.smooth (mem_univ y) h)

theorem Test.imp {Q : A.X → Prop} {T : Prop} (h : T → Test (A:=A) W x Q) :
    Test (A:=A) W x (fun y => T → Q y) := by
  by_cases ht : T
  · obtain ⟨f,ha,hz,hd,he⟩ := h ht
    exact ⟨f,ha,hz,hd,he.mono fun _ hy hz _ => hy hz⟩
  obtain ⟨B⟩ := A.smooth.2.exists_local_plot x
  refine ⟨fun _ => 0,ProjectiveModel.GermAnalytic.of_plot B analyticAt_const,rfl,?_,?_⟩
  · exact .inl ((A.M.eventually_point_iff x _).mp (Eventually.of_forall fun _ => rfl))
  exact (A.M.eventually_point_iff x (fun y => (0:ℂ) = 0 → T → Q (A.M.value y))).mp
    (Eventually.of_forall fun _ _ h' => (ht h').elim)

theorem detects_of_tests {ι : Type} [Fintype ι] {Q : ι → A.X → Prop}
    (h : ∀ i, Test (A:=A) W x (Q i))
    (hd : A.M.Near x (fun y => (∀ i, Q i y) → W.pointOrbitRank y ≤ W.pointOrbitRank x)) :
    DetectsAt (B:=A) W x := by
  classical
  choose f ha hz hd' he using h
  refine ⟨Finset.univ.image f,?_,?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨ha i,hz i,hd' i⟩
  have hh : A.M.Near x (fun y => ∀ i, f i y = 0 → Q i y) := by
    apply (A.M.eventually_point_iff x (fun t => ∀ i, f i (A.M.value t) = 0 → Q i (A.M.value t))).mp
    exact eventually_all.mpr fun i => (A.M.eventually_point_iff x _).mpr (he i)
  exact (hd.and hh).mono fun _ hy ht => hy.1 fun i => hy.2 i (ht (f i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

end
end ZilberPink.Coordinates.ScalarIncidence
