import ZilberPink.AdherenceChart

/-!
# Changing the center while retaining the same analytic tests
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

namespace AttachedChart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {S U : Set E} {x : E} (L : AttachedChart S x U)

theorem nearby : ∀ᶠ y in 𝓝 (0 : Vec L.k),
    ∃ R : AttachedChart S x U, R.g 0 = L.g y := by
  let g := L.g
  let q := L.q
  have hq := L.analytic.continuousAt.eventually (L.inverse.eventually_analyticAt.and L.covers.eventually_nhds)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((L.analytic.eventually_analyticAt.and L.lands).and hq)
  let B := Metric.ball (0 : Vec L.k) r
  filter_upwards [Metric.ball_mem_nhds (0 : Vec L.k) hr] with t ht
  let F := fun y => g (y+t)
  let H := fun z => q z-t
  have h₀ : F 0 = g t := by simp [F]
  have hu := hs ht
  have ha : AnalyticAt ℂ (fun y : Vec L.k => y+t) 0 := analyticAt_id.add analyticAt_const
  refine ⟨⟨L.k,F,H,hu.1.1.comp_of_eq ha (zero_add t),?_,?_,?_,?_⟩,h₀⟩
  · rw [h₀]
    exact hu.2.1.sub analyticAt_const
  · have he : Tendsto (fun y : Vec L.k => y+t) (𝓝 0) (𝓝 t) := by
      simpa only [zero_add] using ha.continuousAt.tendsto
    filter_upwards [he.eventually (Metric.isOpen_ball.eventually_mem ht)] with y hy
    exact ⟨(hs hy).1.2.1,by unfold H F q g; rw [(hs hy).1.2.2,add_sub_cancel_right]⟩
  · rw [h₀]
    filter_upwards [hu.2.2] with z hz hz'
    unfold H F
    rw [sub_add_cancel]
    exact hz hz'
  intro T hT hF
  have h' : g ⁻¹' T ∈ 𝓝 t := by
    have hv : Tendsto (fun y : Vec L.k => y-t) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self] using (show Continuous (fun y : Vec L.k => y-t) by fun_prop).tendsto t
    filter_upwards [hv.eventually hF] with y hy
    simpa [F] using hy
  have hZ (y) (hy : y ∈ B) : ZerosAt (g ⁻¹' T) y :=
    (hT (g y) (hs hy).1.2.1.2).preimage (hs hy).1.1 rfl
  exact L.attached T hT (mem_interior_iff_mem_nhds.mp
    (propagate (convex_ball _ _).isPreconnected hZ ht h' (Metric.mem_ball_self hr)))

end AttachedChart

end
end ZilberPink.ComplexGerms
