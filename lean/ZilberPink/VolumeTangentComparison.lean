import ZilberPink.VolumeTangent

/-!
# Actual endpoint distance dominates the ideal tangent distance
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open Trace.Rectangle
variable {Y : Type} [MetricSpace Y] {u : X → Y} (hd : DenseRange u)
  (hu : ∀ a b, dist (u a) (u b)^2 = V.E a b) (H : HasMidpoints Y) (a : X)

/-- The band is stated at a fixed level. A comparison of two gates
    uses independent choices of its width. -/
structure GatePair (f g : Y → Y) : Prop where
  actual : Isometry f
  ideal : Isometry g
  base : g (u a) = u a
  band : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ V.band a r, f (u x) = g (u x)

variable {f g f' g' : Y → Y}
include hd hu

theorem GatePair.equal {a : X} (h : V.GatePair (u := u) a f g) (x : Y) :
    dist (H.logPoint (u a) (f x)) (H.logPoint (u a) (g x)) = 0 := by
  obtain ⟨r,hr,he⟩ := h.band
  have hm : a ∈ V.band a r := by
    have ht : a ≤ V.sh r a := (V.zero a).symm.le.trans (V.order a hr.le)
    exact (V.mem_band a a).mpr ⟨ht,ht⟩
  exact V.tangent_agree hd hu H a h.actual h.ideal ((he a hm).trans h.base) h.base hr he x

theorem ideal_le_actual (h : V.GatePair (u := u) a f g) (h' : V.GatePair (u := u) a f' g') (x y : Y) :
    dist (H.logPoint (u a) (g x)) (H.logPoint (u a) (g' y)) ≤ dist (f x) (f' y) := by
  have hs := dist_triangle (H.logPoint (u a) (g x)) (H.logPoint (u a) (f x)) (H.logPoint (u a) (g' y))
  have ht := dist_triangle (H.logPoint (u a) (f x)) (H.logPoint (u a) (f' y)) (H.logPoint (u a) (g' y))
  rw [dist_comm (H.logPoint (u a) (g x)) (H.logPoint (u a) (f x)),h.equal V hd hu H x] at hs
  rw [h'.equal V hd hu H y] at ht
  linarith only [hs,ht,H.log_dist (u a) (f x) (f' y)]

end Volume

end
end ZilberPink.Transport
