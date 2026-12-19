import ZilberPink.CurveBoundaryLimit
import ZilberPink.ABOInterior

/-!
# A boundary chart covering the end of a meromorphic disk

At a limit inside the model an ordinary interior chart suffices.
At an omitted limit the rescaled affine ratios give a chart
with a single punctured coordinate.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Metric
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem MeromorphicCurveAt.exists_boundaryChart {f : ℂ → X} (hf : M.MeromorphicCurveAt f 0)
    (hs : M.Smooth) : ∃ D : M.BoundaryChart, ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ∈ D.covered := by
  obtain ⟨j,g,ha,_,he⟩ := hf.exists_limit_chart
  by_cases hi : g 0 ∈ M.affinePiece j (whole X)
  · obtain ⟨x,_,hj,hx⟩ := hi
    obtain ⟨D,hD⟩ := (Classical.choice (interior_boundaryCoordinates hs x)).exists_chart
    have hv : M.Near x (fun y => y ∈ D.covered) :=
      (M.eventually_point_iff x (fun u => M.value u ∈ D.covered)).mp (hD.mono fun u h => h (M.value u) rfl)
    obtain ⟨W,hW,hh⟩ := hv.in_chart hj
    rw [hx] at hW
    refine ⟨D,?_⟩
    filter_upwards [he,(ha.continuousAt.eventually hW).filter_mono nhdsWithin_le_nhds] with z hz hu
    exact hh (f z) hz.1 (hz.2.symm ▸ hu)
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he))
  let a : ℂ := ε
  have hn : a ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hu (w : Vec 1) (hw : w ∈ ball 0 1) : a * w 0 ∈ ball 0 ε := by
    rw [mem_ball_zero_iff,norm_mul,show ‖a‖ = ε by simp [a,abs_of_pos hε]]
    exact mul_lt_of_lt_one_right hε ((norm_le_pi_norm w 0).trans_lt (mem_ball_zero_iff.mp hw))
  let D : M.BoundaryChart := {
    d := 0
    k := 1
    j := j
    U := univ
    open_U := isOpen_univ
    convex_U := convex_univ
    K := {0}
    compact_K := isCompact_singleton
    subset_U := subset_univ _
    nonempty_K := singleton_nonempty _
    F := fun t => g (a * t.2 0)
    analytic := by
      intro t ht
      have hb : AnalyticAt ℂ (fun t : Vec 0 × Vec 1 => a * t.2 0) t :=
        analyticAt_const.mul (analyticAt_pi_iff.mp analyticAt_snd 0)
      exact (h (hu t.2 ht.2)).1.comp_of_eq hb rfl
    divisors := by
      intro p _ w hw
      change g (a * w 0) ∈ _ ↔ _
      constructor
      · intro hh i h₀
        rw [Subsingleton.elim i 0] at h₀
        rw [h₀,mul_zero] at hh
        exact hi hh
      intro hv
      obtain ⟨h₁,h₂⟩ := (h (hu w hw)).2 (mul_ne_zero hn (hv 0))
      exact ⟨_,mem_univ _,h₁,h₂⟩ }
  let w := fun (z : ℂ) (_ : Fin 1) => a⁻¹ * z
  have h₀ : w 0 = 0 := funext fun _ => mul_zero _
  have hc : Continuous w := continuous_pi fun _ => continuous_const.mul continuous_id
  have ht : Tendsto w (𝓝[≠] (0:ℂ)) (𝓝 0) := h₀ ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨D,?_⟩
  filter_upwards [he,ht.eventually (closedBall_mem_nhds _ (Real.exp_pos (-1)))] with z hz hw
  refine ⟨hz.1,0,mem_singleton _,w z,hw,?_⟩
  change M.chart j (f z) = g (a * (a⁻¹ * z))
  rw [mul_inv_cancel_left₀ hn,hz.2]

end
end ZilberPink.Coordinates.ProjectiveModel
