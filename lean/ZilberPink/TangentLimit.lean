import ZilberPink.TangentZoom

/-!
# Ordinary radial limit and midpoint inequality in the rescaled space
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

open Transport
namespace HasMidpoints

variable {X : Type} [MetricSpace X] (H : HasMidpoints X) (a : X)

theorem log_converges (x y : X) :
    Tendsto (H.radial a x y) atTop (𝓝 (dist (H.logPoint a x) (H.logPoint a y))) := by
  have ht := H.log_limit a x y
  have hl : ((zoom a).l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  apply tendsto_order.mpr
  constructor
  · intro r hr
    refine Eventually.of_forall fun n => hr.trans_le (le_of_tendsto ht ?_)
    exact ((eventually_ge_atTop n).filter_mono hl).mono fun _ hn => H.radial_anti a x y hn
  intro r hr
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
  exact (eventually_ge_atTop n).mono fun _ h => (H.radial_anti a x y h).trans_lt hn

include H in
theorem zoom_midpoints : HasMidpoints (zoom a).Point := by
  apply (zoom a).hasMidpoints_of_mids
  intro n
  change @HasMidpoints X (scaled X n)
  intro x y
  refine ⟨H.half x y,fun z => ?_⟩
  have h := mul_le_mul_of_nonneg_left (H.mid x y z) (sq_nonneg ((2:ℝ)^n))
  change 4*((2:ℝ)^n*dist (H.half x y) z)^2 + ((2:ℝ)^n*dist x y)^2 ≤
    2*(((2:ℝ)^n*dist x z)^2+((2:ℝ)^n*dist y z)^2)
  linarith only [h]

end HasMidpoints
end
end ZilberPink.Trace.Rectangle
