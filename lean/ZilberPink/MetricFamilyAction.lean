import ZilberPink.MetricFamily

/-!
# Isometries with bounded displacement of the base act on the ultralimit
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace MetricFamily
open Trace.Rectangle
variable {I : Type} (S : MetricFamily I)

variable (u : ∀ i, S.X i → S.X i) (h : ∀ i, Isometry (u i))
  (hb : ∃ C : ℝ, ∀ᶠ i in (S.l : Filter I), dist (u i (S.base i)) (S.base i) ≤ C)

include h hb in
def move (x : S.Point) : S.Point := ⟨fun i => u i (x.val i),by
  obtain ⟨a,ha⟩ := x.property
  obtain ⟨b,hb'⟩ := hb
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb'] with i hi hi'
  refine (dist_triangle _ (u i (S.base i)) _).trans ?_
  rw [(h i).dist_eq]
  exact add_le_add hi hi'⟩

theorem isometry_move : Isometry (S.move u h hb) := by
  apply Isometry.of_dist_eq
  intro x y
  refine tendsto_nhds_unique (S.limit _ _) ((S.limit x y).congr' ?_)
  exact Eventually.of_forall fun i => ((h i).dist_eq _ _).symm

end MetricFamily

end
end ZilberPink.Transport
