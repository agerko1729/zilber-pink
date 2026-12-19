import ZilberPink.VolumeHalfBand
import ZilberPink.TangentAgreement

/-!
# Isometries agreeing on a shift band have the same action on radial tangent vectors
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open Trace.Rectangle
variable {Y : Type} [MetricSpace Y] {u : X → Y} (hd : DenseRange u)
  (hu : ∀ a b, dist (u a) (u b)^2 = V.E a b)
  (H : HasMidpoints Y) (a : X) {f g : Y → Y} (hf : Isometry f) (hg : Isometry g)
  (ha : f (u a) = u a) (hb : g (u a) = u a)
include hd hu hf hg ha hb

theorem tangent_agree {r : ℝ} (hr : 0 < r) (he : ∀ x ∈ V.band a r, f (u x) = g (u x)) (y : Y) :
    dist (H.logPoint (u a) (f y)) (H.logPoint (u a) (g y)) = 0 := by
  refine H.log_equal_of_dense (u a) hf hg ha hb hd ?_ y
  intro x
  filter_upwards [V.eventually_point_band hu H a hr x] with n hn
  exact closure_minimal (by rintro _ ⟨z,hz,rfl⟩; exact he z hz)
    (isClosed_eq hf.continuous hg.continuous) hn

end Volume

end
end ZilberPink.Transport
