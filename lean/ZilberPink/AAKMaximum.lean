import ZilberPink.AAKLevi
import ZilberPink.RegularSheet
import ZilberPink.GenericImmersion
import ZilberPink.ZariskiDensity

/-!
# Sampling on any subvariety in a relatively compact chart

Avoid even a singular center by amplifying the exponential
penalty until a maximum with nonzero barrier lies in the
specified neighborhood. Only the chart radius and the upper
bound on the tests enter the differential estimate.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k : ℕ} (M : ProjectiveModel X n)
    {Z : Subvariety X} {K : Set M.Points} {x : X} {j : Fin n} {q : Fin k → X → ℂ} {r ε : ℝ}

theorem exists_differential_sample (hK : IsCompact K) (hx : M.point x ∈ K) (hz : x ∈ (Z : Set X))
    (hj : ∀ u ∈ K, M.rep (M.value u) j ≠ 0)
    (ha : ∀ u ∈ K, ∀ i, M.GermAnalytic (q i) (M.value u))
    (hr : 0 < r) (he : 0 < ε)
    (hgap : ∀ u ∈ K, sqLength (M.chart j (M.value u) - M.chart j x) < r → u ∈ interior K)
    (hb : ∀ u ∈ K, ε * (∑ i, ‖q i (M.value u)‖) ≤ r / 2) :
    ∃ y ∈ (Z : Set X), M.point y ∈ interior K ∧ sqLength (M.chart j y - M.chart j x) < r ∧
      ∃ B : M.ImmersedPlot Z y (Order.height Z).toNat, ∀ i v,
        ‖fderiv ℂ (q i ∘ B.g) 0 v‖^2 ≤ 4 * ‖q i y‖ * (sqLength (fderiv ℂ (M.chart j ∘ B.g) 0 v) / ε) := by
  obtain ⟨D,hD,hn,hreg⟩ := M.generic_immersedPlot Z
  let T := K ∩ M.value ⁻¹' (Z : Set X)
  have hT : IsCompact T := hK.inter_right (Z.isClosed.preimage M.continuous_value)
  let a := fun u : M.Points => M.chart j (M.value u) - M.chart j x
  let f := fun u : M.Points => sqLength (a u) - ε * ∑ i, ‖q i (M.value u)‖
  let W := {u | sqLength (a u) < r}
  have hax : a (M.point x) = 0 := sub_self _
  have hfx : f (M.point x) < r / 2 := by
    unfold f
    rw [hax,sqLength_zero]
    have hn : 0 ≤ ∑ i, ‖q i (M.value (M.point x))‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith [mul_nonneg he.le hn]
  have hf (u) (hu : u ∈ K) : ContinuousAt f u := by
    have h₁ : ContinuousAt a u := (M.continuousAt_chart (hj u hu)).sub continuousAt_const
    have h₂ : ContinuousAt (fun w => ∑ i, ‖q i (M.value w)‖) u :=
      tendsto_finsetSum _ fun i _ => (ha u hu i).continuousAt.norm
    exact (continuous_sqLength.continuousAt.comp h₁).sub (continuousAt_const.mul h₂)
  have hc (u) (hu : u ∈ T) (hne : u ∉ W) : r / 2 ≤ f u := by
    have hh : r ≤ sqLength (a u) := le_of_not_gt hne
    unfold f
    linarith [hb u hu.1]
  have hinner := hgap (M.point x) hx (show sqLength (a (M.point x)) < r by rw [hax,sqLength_zero]; exact hr)
  have hdense : M.point x ∈ closure (M.value ⁻¹' ((Z : Set X) \ D)) := by
    rw [M.closure_diff hD hn]
    exact hz
  obtain ⟨u,⟨hu,hu'⟩,huK,huf⟩ := ((mem_closure_iff_frequently.mp hdense).and_eventually
    (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hinner) ((hf _ hx).eventually_lt continuousAt_const hfx))).exists
  obtain ⟨b,hb₀,hb'⟩ := exists_chart_barrier hD (hj u huK) hu'
  have hcont : ContinuousOn (fun w => ‖b (M.value w)‖) T :=
    fun w hw => (hb' _ (hj w hw.1)).1.continuousAt.norm.continuousWithinAt
  obtain ⟨δ,hd,w,hw,hw',hbw,hm⟩ := exists_damped_max hT (fun u hu => (hf u hu.1).continuousWithinAt)
    hcont hc ⟨huK,hu⟩ huf (norm_pos_iff.mpr hb₀)
  have hwK := hgap w hw.1 hw'
  obtain ⟨B⟩ := hreg (M.value w) hw.2 (fun hh => (norm_pos_iff.mp hbw) ((hb' _ (hj w hw.1)).2 hh))
  let F := fun t => M.chart j (B.g t) - M.chart j x
  have hB := B.plot.analytic_chart (B.center.symm ▸ hj w hw.1)
  have hF : AnalyticAt ℂ F 0 := hB.fun_sub analyticAt_const
  have hq (i) : AnalyticAt ℂ (q i ∘ B.g) 0 := (B.center.symm ▸ ha w hw.1 i).plot B.plot
  have hb : AnalyticAt ℂ (b ∘ B.g) 0 := (B.center.symm ▸ (hb' _ (hj w hw.1)).1).plot B.plot
  have ht : Tendsto (M.point ∘ B.g) (𝓝 0) (𝓝 w) := by
    simpa only [Function.comp_apply,B.center,point_value] using B.plot.continuousAt_point.tendsto
  have hmax : IsLocalMax (fun t => ‖(b ∘ B.g) t‖ * Real.exp (-δ * (sqLength (F t) - ε * ∑ i, ‖(q i ∘ B.g) t‖))) 0 := by
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hwK),B.lands] with t ht hZ
    have hh := hm (show M.point (B.g t) ∈ T from ⟨ht,hZ⟩)
    simpa only [f,a,F,Function.comp_apply,value_point,B.center] using hh
  have hb₀ : (b ∘ B.g) 0 ≠ 0 := by simpa only [Function.comp_apply,B.center] using norm_pos_iff.mp hbw
  have he' : fderiv ℂ F 0 = fderiv ℂ (M.chart j ∘ B.g) 0 := fderiv_sub_const _
  refine ⟨M.value w,hw.2,hwK,hw',B,fun i v => ?_⟩
  simpa only [he',Function.comp_apply,B.center] using Sampling.differential_le_of_max hF hq hb hb₀ he hd hmax v i

end ZilberPink.Coordinates.ProjectiveModel
