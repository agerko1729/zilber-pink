import ZilberPink.PeriodCornerContinuous
import ZilberPink.ExtensionGeometryHorizontal

/-!
# Analyticity across the walls where the period has a limit
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

theorem generic_box {I : Set (Fin n)} (hx : x ∈ Metric.ball 0 1) : box I ∈ generic x := by
  have hh (i : Fin n) : ∀ᶠ t in generic x, t i ≠ 0 :=
    ⟨fun t => t i,analyticAt_pi_iff.mp analyticAt_id i,
      (mem_closure_iff_frequently.mp (dense_torus x)).mono (fun _ ht => ht i),
      Eventually.of_forall fun _ h => h⟩
  filter_upwards [generic_le_nhds (Metric.isOpen_ball.mem_nhds hx),eventually_all.mpr hh] with y hy h
  exact ⟨hy,fun i _ => h i⟩

theorem ClusterTest.analytic {Y : Type} [TopologicalSpace Y] [Nonempty Y] [T2Space Y] [LocallyCompactSpace Y]
    {I : Set (Fin n)} {q : Vec n → Y} (h : ClusterTest I q) (hc : ∀ t ∈ box I, ContinuousAt q t)
    (hx : x ∈ extended I q) {U : Set Y} (ho : IsOpen U) (hu : limit I q x ∈ U) {a : Y → Vec k}
    (ha : ∀ y ∈ U, ContinuousAt a y) (hf : ∀ t ∈ box I, q t ∈ U → AnalyticAt ℂ (a ∘ q) t) :
    AnalyticAt ℂ (a ∘ limit I q) x := by
  have hn := h.near hx (ho.mem_nhds hu)
  have he := limit_eq_on hc
  have ht : ∀ᶠ t in generic x, AnalyticAt ℂ (a ∘ limit I q) t := by
    filter_upwards [generic_box (I := I) hx.1,hn.filter_mono generic_le_nhds] with t ht hv
    exact (hf t ht (he ht ▸ hv.2)).congr
      (((open_box I).eventually_mem ht).mono fun v h => congrArg a (he h).symm)
  refine analyticAt_pi_iff.mpr fun i => HorizontalExtension.analyticAt_of_generic
    (ht.mono fun _ h => analyticAt_pi_iff.mp h i) ?_
  exact hn.mono fun t ht => (continuous_apply i).continuousAt.comp
    ((ha _ ht.2).comp (h.continuous ht.1))

end ArcResolution
end
end ZilberPink.Coordinates
