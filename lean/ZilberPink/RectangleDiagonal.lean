import ZilberPink.RectangleMidpoint

/-!
# From a square to the doubled reading via two midpoint comparisons
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

/-- The positions of the four vertices, the product midpoint and the
    doubled external reading with the main component held at the endpoint. -/
structure Square (b e p u m q : X) (a : ℝ) : Prop where
  be : dist b e ^ 2 = a^2
  pu : dist p u ^ 2 = a^2
  pe : dist p e ^ 2 = a^2
  bu : dist b u ^ 2 = a^2
  bp : dist b p ^ 2 = 2*a^2
  eu : dist e u ^ 2 = 2*a^2
  bm : 2 * dist b m ^ 2 = a^2
  pm : 2 * dist p m ^ 2 = a^2
  mq : 2 * dist m q ^ 2 = 5*a^2
  eq : dist e q ^ 2 = 2*a^2
  pq : dist p q ^ 2 = a^2

variable {b e p u m q : X} {a : ℝ} (h : HasMidpoints X) (s : Square b e p u m q a)
include h s

theorem Square.doubled : 4*a^2 ≤ dist u q ^ 2 := by
  have h₁ : Midpoint b p m := midpoint_of_dist h (by linarith only [s.bm,s.pm,s.bp])
  have h₂ : Midpoint e u m := diagonals_share h h₁ (by rw [s.be,s.pe,s.bu,s.pu,s.bp,s.eu]; linarith)
  linarith only [h₂ q,s.mq,s.eu,s.eq]

theorem Square.extended : Midpoint u q p := by
  apply midpoint_of_dist h
  rw [dist_comm u p,dist_comm q p,s.pu,s.pq]
  linarith only [s.doubled h]

/-- The lower bound in ADC (H5) uses only the reading at amplitude two
    and the product distances of the test state from two other states. -/
theorem Square.lower (w : X) (H D : ℝ)
    (hp : dist p w ^ 2 = (H-1)^2*a^2 + D) (hq : dist q w ^ 2 = (H-2)^2*a^2 + D) :
    H^2*a^2 + D ≤ dist u w ^ 2 := by
  have h₁ := s.extended h w
  rw [hp,hq] at h₁
  nlinarith only [h₁,s.doubled h]

end
end ZilberPink.Trace.Rectangle
