import ZilberPink.TangentLimit

/-!
# Squared tangent distances on a two-dimensional apartment
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

open Transport
namespace HasMidpoints

variable {X : Type} [MetricSpace X] (H : HasMidpoints X) (a : X)

/-- Squared lengths on the two independent axes. Degenerate axes
    are allowed. -/
structure Plane (a : X) (A B : ℝ) where
  p : ℝ → ℝ → X
  origin : p 0 0 = a
  square : ∀ x y u v, dist (p x y) (p u v) ^ 2 = A * (x-u)^2 + B * (y-v)^2

variable {a} {A B : ℝ} (L : Plane a A B)

theorem Plane.half (x y : ℝ) : H.half a (L.p x y) = L.p (x/2) (y/2) := by
  have hm := H.mid a (L.p x y) (L.p (x/2) (y/2))
  have hs (u v : ℝ) : dist a (L.p u v)^2 = A * (0-u)^2 + B * (0-v)^2 := by
    simpa only [L.origin] using L.square 0 0 u v
  rw [hs,hs,L.square] at hm
  apply eq_of_dist_eq_zero
  nlinarith only [hm]

theorem Plane.point (x y : ℝ) (n : ℕ) :
    H.point a n (L.p x y) = L.p (x/2^n) (y/2^n) := by
  induction n with
  | zero => simp [HasMidpoints.point]
  | succ n ih => rw [HasMidpoints.point,ih,L.half,pow_succ,div_div,div_div]

theorem Plane.radial (x y u v : ℝ) (n : ℕ) :
    H.radial a (L.p x y) (L.p u v) n ^ 2 = A * (x-u)^2 + B * (y-v)^2 := by
  rw [HasMidpoints.radial,L.point,L.point,mul_pow,L.square]
  field_simp

theorem Plane.log_square (x y u v : ℝ) :
    dist (H.logPoint a (L.p x y)) (H.logPoint a (L.p u v))^2 = A * (x-u)^2 + B * (y-v)^2 :=
  tendsto_nhds_unique ((H.log_converges a _ _).pow 2) (by
    simp only [L.radial H]
    exact tendsto_const_nhds)

end HasMidpoints
end
end ZilberPink.Trace.Rectangle
