import ZilberPink.AAKBasis

/-!
# Uniform bounds on all normalized tangent bases near a graph center
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n m : ℕ} {M : ProjectiveModel X n}
    {x : X} {j : Fin n} {F : X → Vec m}

theorem GermAnalytic.in_chart (hF : M.GermAnalytic F x) (hj : M.rep x j ≠ 0) :
    ∃ G : Vec n → Vec m, AnalyticAt ℂ G (M.chart j x) ∧ M.Near x (fun y => F y = G (M.chart j y)) := by
  obtain ⟨l,hl,G,hG,he⟩ := hF
  let A := fun v : Vec n => fun i => v i / v l
  have ha (i) : AnalyticAt ℂ (fun v : Vec n => v i) (M.chart j x) := analyticAt_pi_iff.mp analyticAt_id i
  have hA : AnalyticAt ℂ A (M.chart j x) := analyticAt_pi_iff.mpr fun i => (ha i).div (ha l) (div_ne_zero hl hj)
  have h (y : X) (hy : M.rep y j ≠ 0) : A (M.chart j y) = M.chart l y :=
    funext fun _ => div_div_div_cancel_right₀ hy _ _
  obtain ⟨U,hU,hu⟩ := he.in_chart hj
  refine ⟨G ∘ A,hG.comp_of_eq hA (h x hj),j,hj,U,hU,fun y hy hv => ?_⟩
  exact (hu y hy hv).trans (congrArg G (h y hy)).symm

/-- The same bound works for different subvarieties, dimensions and even
different matrices realizing the projection of the displayed velocities. -/
theorem GermAnalytic.bound_graphBasis (hF : M.GermAnalytic F x) (hj : M.rep x j ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ M.Near x (fun y => ∀ (d : ℕ) (Z : Subvariety X)
      (B : M.ImmersedPlot Z y d) (P : Matrix (Fin n) (Fin m) ℂ) (s : Fin d → Fin n)
      (W : Matrix (Fin m) (Fin d) ℂ), B.GraphBasis j F P s W → ∀ i, ‖W.col i‖ ≤ C) := by
  obtain ⟨G,hG,he⟩ := hF.in_chart hj
  let C := ‖fderiv ℂ G (M.chart j x)‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have h : ∀ᶠ u in 𝓝 (M.chart j x), AnalyticAt ℂ G u ∧ ‖fderiv ℂ G u‖ < C :=
    hG.eventually_analyticAt.and (hG.fderiv.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _))
  have hh : M.Near x (fun y => M.rep y j ≠ 0 ∧ AnalyticAt ℂ G (M.chart j y) ∧ ‖fderiv ℂ G (M.chart j y)‖ < C) :=
    ⟨j,hj,_,h,fun _ h h' => ⟨h,h'⟩⟩
  refine ⟨C,hC,(he.near.and hh).mono fun y hy d Z B P s W hW i => ?_⟩
  have ha := B.plot.analytic_chart (B.center.symm ▸ hy.2.1)
  have hf : AnalyticAt ℂ G ((M.chart j ∘ B.g) 0) := by rw [Function.comp_apply,B.center]; exact hy.2.2.1
  have he' : M.Near (B.g 0) (fun y => F y = G (M.chart j y)) := by rw [B.center]; exact hy.1
  have ht : F ∘ B.g =ᶠ[𝓝 0] G ∘ (M.chart j ∘ B.g) := B.plot.eventually_of_near he'
  obtain ⟨t,hw,hv⟩ := hW.lifts i
  rw [hw,ht.fderiv_eq,fderiv_comp _ hf.differentiableAt ha.differentiableAt,Function.comp_apply,B.center,
    ContinuousLinearMap.comp_apply,← hv]
  have hn : ‖(P * W).col i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun k => hW.bound k i)
  exact ((fderiv ℂ G (M.chart j y)).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hn).trans hy.2.2.2.le)

end ZilberPink.Coordinates.ProjectiveModel
