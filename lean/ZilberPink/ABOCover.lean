import ZilberPink.ABOChart

/-!
# From local boundary coordinates to a finite cover

The compact space may be a modification of a compactification.
The map to it selects a lift of each base point. Only the
coordinate description of the projection is needed.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Metric
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace T]
    {n : ℕ} (M : ProjectiveModel X n)

/-- At the center the omitted set pulls back to the union
of the last coordinate hyperplanes. At interior points
there may be no such hyperplanes. -/
structure BoundaryCoordinates (f : X → T) (x : T) where
  d : ℕ
  k : ℕ
  j : Fin n
  c : T → Vec d × Vec k
  center : c x = 0
  continuous : ContinuousAt c x
  F : Vec d × Vec k → Vec n
  analytic : AnalyticAt ℂ F 0
  divisors : ∀ᶠ t in 𝓝 0, F t ∈ M.affinePiece j (whole X) ↔ ∀ i, t.2 i ≠ 0
  projection : ∀ᶠ t in 𝓝 x, ∀ y, f y = t → M.rep y j ≠ 0 ∧ M.chart j y = F (c t)

variable {M} {f : X → T} {x : T}

theorem BoundaryCoordinates.exists_chart (A : M.BoundaryCoordinates f x) :
    ∃ D : M.BoundaryChart, ∀ᶠ t in 𝓝 x, ∀ y, f y = t → y ∈ D.covered := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (A.analytic.eventually_analyticAt.and A.divisors)
  let a : ℂ := ε
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hsmall {t : Vec A.d × Vec A.k} (ht : t ∈ ball 0 1 ×ˢ ball 0 1) : a • t ∈ ball 0 ε := by
    have hn : ‖t‖ < 1 := max_lt (mem_ball_zero_iff.mp ht.1) (mem_ball_zero_iff.mp ht.2)
    rw [mem_ball_zero_iff,norm_smul,show ‖a‖ = ε by simp [a,abs_of_pos hε]]
    exact mul_lt_of_lt_one_right hε hn
  let D : M.BoundaryChart := {
    d := A.d
    k := A.k
    j := A.j
    U := ball 0 1
    open_U := isOpen_ball
    convex_U := convex_ball _ _
    K := closedBall 0 (Real.exp (-1))
    compact_K := isCompact_closedBall _ _
    subset_U := closedBall_subset_ball (Real.exp_lt_one_iff.mpr (by norm_num))
    nonempty_K := ⟨0,mem_closedBall_self (Real.exp_pos _).le⟩
    F := fun t => A.F (a • t)
    analytic := fun t ht => (h (hsmall ht)).1.comp_of_eq (analyticAt_const.fun_smul analyticAt_id) rfl
    divisors := by
      intro p hp w hw
      rw [(h (hsmall (t := (p,w)) ⟨hp,hw⟩)).2]
      change (∀ i, a * w i ≠ 0) ↔ _
      simp [ha] }
  let c := fun t => a⁻¹ • A.c t
  have hc : Tendsto c (𝓝 x) (𝓝 0) := by
    have ht : ContinuousAt c x := continuousAt_const.smul A.continuous
    simpa [c,A.center] using ht.tendsto
  have hh := hc.eventually (closedBall_mem_nhds _ (Real.exp_pos (-1)))
  refine ⟨D,?_⟩
  filter_upwards [hh,A.projection] with t ht he y hy
  obtain ⟨hj,hf⟩ := he y hy
  have hv := mem_closedBall_zero_iff.mp ht
  refine ⟨hj,(c t).1,mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hv),
    (c t).2,mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hv),?_⟩
  change M.chart A.j y = A.F (a • c t)
  simpa only [c,smul_smul,mul_inv_cancel₀ ha,one_smul] using hf

theorem exists_boundary_cover [CompactSpace T]
    (h : ∀ t, Nonempty (M.BoundaryCoordinates f t)) :
    ∃ C : Finset M.BoundaryChart, ∀ y, ∃ D ∈ C, y ∈ D.covered := by
  classical
  choose D hD using fun t => (Classical.choice (h t)).exists_chart
  let W := fun t => {s | ∀ y, f y = s → y ∈ (D t).covered}
  obtain ⟨E,_,he⟩ := isCompact_univ.elim_nhds_subcover W fun t _ => hD t
  refine ⟨E.image D,fun y => ?_⟩
  obtain ⟨t,ht,hy⟩ := mem_iUnion₂.mp (he (mem_univ (f y)))
  exact ⟨D t,Finset.mem_image.mpr ⟨t,ht,rfl⟩,hy y rfl⟩

end
end ZilberPink.Coordinates.ProjectiveModel
