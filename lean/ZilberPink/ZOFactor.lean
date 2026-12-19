import ZilberPink.ZOSpecializes
import ZilberPink.TupleChartBase

/-!
# Factoring the low germ through the ordinary chart
-/

namespace ZilberPink.Specialization.Chart

open Filter Coordinates Precision
open scoped Topology
noncomputable section

variable {m d : ℕ} {p : Vec m} (C : Chart p d)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {z : ℕ → Vec m}

def parameter (w : Vec m) := w ∘ C.idx - p ∘ C.idx

theorem analytic_parameter (w : Vec m) : AnalyticAt ℂ C.parameter w :=
  (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (C.idx i)).sub analyticAt_const

theorem tendsto_parameter (h : NearRepresentative L u g p z) :
    Tendsto (C.parameter ∘ z) (L : Filter ℕ) (𝓝 0) := by
  simpa only [parameter,sub_self] using (C.analytic_parameter p).continuousAt.tendsto.comp h.tendsto

theorem eventually_factor (h : NearRepresentative L u g p z) (N : Locus.MaximalSystem L u z) :
    ∀ᶠ a in (L : Filter ℕ), C.g ∘ (C.parameter ∘ (N.chart a).c) =ᶠ[𝓝 0] (N.chart a).c := by
  filter_upwards [h.tendsto.eventually C.recover.eventually_nhds,h.local_specializes N] with a ha hz
  let B := N.chart a
  have ht : Tendsto B.c (𝓝 0) (𝓝 (z a)) := by
    simpa only [B.center] using B.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually ha,ht.eventually hz,B.equation] with t ha hz he
  apply ha
  apply hz
  rw [he,add_sub_cancel_left]
  exact (Locus.range_directions _ _).mp ⟨t,rfl⟩

theorem eventually_tangent (h : NearRepresentative L u g p z) (N : Locus.MaximalSystem L u z) :
    ∀ᶠ a in (L : Filter ℕ), C.g (C.parameter (z a)) = z a ∧
      ∀ v, (Locus.atPoint (N.p a) (z a)).mulVec v ∈ Locus.free N.s →
        v ∈ Set.range (fderiv ℂ C.g (C.parameter (z a))) := by
  filter_upwards [C.eventually_factor h N,(C.tendsto_parameter h).eventually C.analytic.eventually_analyticAt]
    with a he ha
  let B := N.chart a
  have h₀ : (C.parameter ∘ B.c) 0 = C.parameter (z a) := congrArg C.parameter B.center
  have hD : DifferentiableAt ℂ C.g ((C.parameter ∘ B.c) 0) := by
    rw [h₀]
    exact ha.differentiableAt
  constructor
  · simpa only [Function.comp_apply,(N.chart a).center] using he.eq_of_nhds
  intro v hv
  obtain ⟨w,hw⟩ := (B.tangent v).mpr hv
  refine ⟨fderiv ℂ (C.parameter ∘ B.c) 0 w,?_⟩
  have hh := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hD ((C.analytic_parameter _).comp B.analytic).differentiableAt,h₀] at hh
  exact (DFunLike.congr_fun hh w).trans hw

end
end ZilberPink.Specialization.Chart
