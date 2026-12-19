import ZilberPink.AAGCurveDefs
import ZilberPink.AAGSmooth

/-!
# Smooth charts and lifting of plots
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open Set Filter PathCover
open scoped Topology

variable {T : Type} [TopologicalSpace T] {n : ℕ} {N : ProjectiveModel T n}
  {P : Finset ℂ} (G : N.CurveProjection P)

include G in
theorem smooth : N.SmoothOfDim 1 := by
  let f := (AffineLine.classicalLine P).symm ∘ G.regular.onPoints
  have hc : IsCoveringMap f := G.cover.homeomorph_comp _
  have ho := (isOpen_punctured P).isOpenMap_subtype_val.comp hc.isOpenMap
  refine N.smooth_curve_of_open_germs ho (continuous_subtype_val.comp hc.continuous)
    G.coord_ne G.param (fun u => G.parameter (N.value u)) fun u => ?_
  obtain ⟨b,hb,hl⟩ := G.local_form (N.value u)
  exact ⟨b,hb,(N.eventually_point_iff (N.value u) _).mpr hl⟩

theorem plot_of_lift {d : ℕ} {g : Vec d → T} (hc : ContinuousAt (N.point ∘ g) 0)
    (hf : (AffineLine.model P).Plot (G.f ∘ g)) : N.Plot g := by
  have ha := analyticAt_pi_iff.mp (hf.analytic_chart (j := 0) (by simp)) 1
  have ht : AnalyticAt ℂ (AffineLine.coord ∘ G.f ∘ g) 0 := by
    simpa [Function.comp_def] using ha
  obtain ⟨b,hb,hl⟩ := G.local_form (g 0)
  have he := (N.eventually_point_iff (g 0) (fun v =>
    N.chart G.j (N.value v) = b (AffineLine.coord (G.f (N.value v))))).mpr hl
  refine ⟨G.j,.of_forall (fun t => G.coord_ne _),(hb.comp_of_eq ht rfl).congr ?_⟩
  exact (hc.tendsto.eventually he).mono fun _ h => h.symm

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection
