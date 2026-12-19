import ZilberPink.ZTUniform
import ZilberPink.YPLift

/-!
# Uniform comparison on translates of a compact neighborhood
-/

namespace ZilberPink.Coordinates.TraceBound

open Set Filter Metric PathCover
open scoped Topology

variable {Y : Type*} [TopologicalSpace Y] {d : ℕ} {x : Y} (A : Parameter x d)

include A in
theorem Parameter.compact : ∃ K ∈ 𝓝 x, IsCompact K := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp A.gc
  let B := closedBall (0 : Vec d) (r / 2)
  have hc : ContinuousOn A.g B := fun _ hy =>
    (h (closedBall_subset_ball (half_lt_self hr) hy)).1.continuousWithinAt
  refine ⟨A.g '' B, ?_, (isCompact_closedBall _ _).image_of_continuousOn hc⟩
  filter_upwards [A.qc, A.to_origin.eventually (closedBall_mem_nhds _ (half_pos hr))] with y hy he
  exact ⟨A.q y, he, hy.2⟩

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (hs : M.Smooth) (e : Y ≃ₜ M.Points) (w : Y)

include hs

theorem compact_comparison : ∃ K : Set (Total w), K ∈ 𝓝 (PathCover.point w) ∧ IsCompact K ∧
    ∀ a : FundamentalGroup Y w, Controls (e ∘ Total.proj) K (deck a '' K) := by
  have hp := parameter_cover hs.2 e w
  obtain ⟨A, _⟩ := lift_parameter hs.2 hp (PathCover.point w)
  obtain ⟨K, hK, hc⟩ := A.compact
  exact ⟨K, hK, hc, fun a => controls_compact hs.2 hp hK (hc.image (continuous_deck a))⟩

end ZilberPink.Coordinates.TraceBound
