import ZilberPink.ABOChart

/-!
# A boundary chart from a divisor germ lifting a filter

The rescaling is the same as in `BoundaryCoordinates.exists_chart`.
Here it suffices that the image of every parameter neighborhood
contains almost all members of the filter.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Metric ComplexGerms
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

theorem exists_chart_of_divisor_lift [IrreducibleSpace X] {F : Filter X}
    {j : Fin n} (hj : ∀ᶠ x in F, M.rep x j ≠ 0) {d k : ℕ} {g : Vec d × Vec k → Vec n}
    (hg : AnalyticAt ℂ g 0) (hl : map (M.chart j) F ≤ map g (𝓝 0))
    (hd : ∀ᶠ t in 𝓝 0, g t ∈ M.affinePiece j (whole X) ↔ ∀ i, t.2 i ≠ 0) :
    ∃ D : M.BoundaryChart, D.covered ∈ F := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and hd)
  let a : ℂ := ε
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hsmall {t : Vec d × Vec k} (ht : t ∈ ball 0 1 ×ˢ ball 0 1) : a • t ∈ ball 0 ε := by
    have hn : ‖t‖ < 1 := max_lt (mem_ball_zero_iff.mp ht.1) (mem_ball_zero_iff.mp ht.2)
    rw [mem_ball_zero_iff,norm_smul,show ‖a‖ = ε by simp [a,abs_of_pos hε]]
    exact mul_lt_of_lt_one_right hε hn
  let D : M.BoundaryChart := {
    d := d
    k := k
    j := j
    U := ball 0 1
    open_U := isOpen_ball
    convex_U := convex_ball _ _
    K := closedBall 0 (Real.exp (-1))
    compact_K := isCompact_closedBall _ _
    subset_U := closedBall_subset_ball (Real.exp_lt_one_iff.mpr (by norm_num))
    nonempty_K := ⟨0,mem_closedBall_self (Real.exp_pos _).le⟩
    F := fun t => g (a • t)
    analytic := fun t ht => (h (hsmall ht)).1.comp_of_eq (analyticAt_const.fun_smul analyticAt_id) rfl
    divisors := by
      intro p hp w hw
      rw [(h (hsmall (t := (p,w)) ⟨hp,hw⟩)).2]
      change (∀ i, a * w i ≠ 0) ↔ _
      simp [ha] }
  let c := fun t : Vec d × Vec k => a⁻¹ • t
  have hc : Tendsto c (𝓝 0) (𝓝 0) := by
    have ht : ContinuousAt c 0 := continuousAt_const.smul continuousAt_id
    simpa [c] using ht.tendsto
  have hh := hc.eventually (closedBall_mem_nhds _ (Real.exp_pos (-1)))
  have hi : ∀ᶠ y in F, M.chart j y ∈ g '' {t | c t ∈ closedBall 0 (Real.exp (-1))} :=
    le_map_iff.mp hl _ hh
  refine ⟨D,?_⟩
  filter_upwards [hj,hi] with y hj hi
  obtain ⟨t,ht,he⟩ := hi
  have hv := mem_closedBall_zero_iff.mp ht
  refine ⟨hj,(c t).1,mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hv),
    (c t).2,mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hv),?_⟩
  change M.chart j y = g (a • c t)
  simpa only [c,smul_smul,mul_inv_cancel₀ ha,one_smul] using he.symm

end
end ZilberPink.Coordinates.ProjectiveModel
