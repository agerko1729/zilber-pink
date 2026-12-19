import ZilberPink.ACIBoundary
import ZilberPink.ACBCircle
import Mathlib.Analysis.Complex.Schwarz

/-!
# A bound on a smaller disk

When two functions with harmonic comparison have
sum close to its central value, approximate one
boundary function harmonically. Comparison for
the other bounds the approximation at the center.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Set Metric Filter
open scoped Topology

noncomputable def innerRatio : ℝ :=
  (Real.exp (119/100) - Real.exp (111/100)) / (2 * Real.exp 2)

theorem innerRatio_pos : 0 < innerRatio :=
  div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by positivity)

theorem innerRatio_lt : innerRatio < 1 := by
  rw [innerRatio,div_lt_one (by positivity)]
  have he : Real.exp (119/100) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  linarith only [he,Real.exp_pos 2, Real.exp_pos (111/100)]

private theorem harmonic_inner {R : ℝ} (hr : 0 < R) {b : ℂ → ℂ} (hb : ∀ z, AnalyticAt ℂ b z)
    (h₀ : (b 0).re ≤ 111/100) (hh : ∀ z : ℂ, ‖z‖ = R → (b z).re ≤ 2)
    {z : ℂ} (hz : ‖z‖ ≤ innerRatio * R) : (b z).re ≤ 119/100 := by
  let g := Complex.exp ∘ b
  have hg : Differentiable ℂ g := fun t => (analyticAt_cexp.comp (hb t)).differentiableAt
  have he (t) : ‖g t‖ = Real.exp (b t).re := Complex.norm_exp _
  have hnorm (t) (ht : t ∈ ball 0 R) : ‖g t‖ ≤ Real.exp 2 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl _ (subset_closure ht)
    intro u hu
    rw [he,Real.exp_le_exp]
    exact hh u (by simpa using frontier_ball_subset_sphere hu)
  have hmap : MapsTo g (ball 0 R) (closedBall (g 0) (2 * Real.exp 2)) := by
    intro t ht
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [hnorm t ht,hnorm 0 (mem_ball_self hr)])
  have ht : z ∈ ball 0 R := by simpa using hz.trans_lt (mul_lt_of_lt_one_left hr innerRatio_lt)
  have hl := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg.differentiableOn hmap ht
  rw [dist_eq_norm,dist_zero_right] at hl
  have hu := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * Real.exp 2 / R by positivity)
  have hy : 2 * Real.exp 2 / R * (innerRatio * R) = Real.exp (119/100) - Real.exp (111/100) := by
    unfold innerRatio
    field_simp
  have hx := norm_sub_norm_le (g z) (g 0)
  rw [he,he] at hx
  apply Real.exp_le_exp.mp
  linarith only [hx,hl,hu,hy,Real.exp_le_exp.mpr h₀]

theorem paired_inner {R : ℝ} (hr : 0 < R) {u v : ℂ → ℝ}
    (hu : ∀ z, ‖z‖ ≤ R → ContinuousAt u z ∧ MaximumGerm u z)
    (hv : ∀ z, ‖z‖ ≤ R → ContinuousAt v z ∧ MaximumGerm v z)
    (h₀ : v 0 = 1) (hh : ∀ z, ‖z‖ = R → u z ≤ 5/4 ∧ u z + v z ≤ 21/10)
    {z : ℂ} (hz : ‖z‖ ≤ innerRatio * R) : u z ≤ 6/5 := by
  have hc : ContinuousOn u (sphere 0 R) := by
    intro x hx
    exact (hu x (le_of_eq (by simpa using hx))).1.continuousWithinAt
  obtain ⟨b,hb,he⟩ := exists_harmonic_approx hc (by norm_num : (0:ℝ) < 1/100)
  have ht (x) : ContinuousAt (fun y => (b y).re) x := Complex.continuous_re.continuousAt.comp (hb x).continuousAt
  have hv' : v 0 + (b 0).re ≤ 211/100 := by
    refine le_on_disk (u := fun t => v t + (b t).re) hr
      (fun x hx => ⟨(hv x hx).1.add (ht x),(hv x hx).2.add_re (hb x)⟩) ?_ (by simpa using hr.le)
    intro x hx
    linarith only [(hh x hx).2,(abs_lt.mp (he x hx)).2]
  have hu' : u z - (b z).re ≤ 1/100 := by
    refine le_on_disk (u := fun t => u t - (b t).re) hr
      (fun x hx => ⟨(hu x hx).1.sub (ht x),(hu x hx).2.add_re (hb x).neg⟩) ?_
      (hz.trans (mul_lt_of_lt_one_left hr innerRatio_lt).le)
    intro x hx
    linarith only [(abs_lt.mp (he x hx)).1]
  have hl := harmonic_inner hr hb (by linarith only [h₀,hv'])
    (fun x hx => by linarith only [(hh x hx).1,(abs_lt.mp (he x hx)).2]) hz
  linarith only [hu',hl]

end ZilberPink.Coordinates.PuncturedLine
