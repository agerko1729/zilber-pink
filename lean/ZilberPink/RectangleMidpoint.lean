import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-!
# The quadrilateral inequality and the equality case used in ADC §H3
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

/-- The squared-distance inequality at a midpoint. No completion is required. -/
def Midpoint (x y m : X) : Prop :=
  ∀ z : X, 4 * dist m z ^ 2 + dist x y ^ 2 ≤ 2 * (dist x z ^ 2 + dist y z ^ 2)

def HasMidpoints (X : Type*) [PseudoMetricSpace X] : Prop := ∀ x y : X, ∃ m, Midpoint x y m

theorem midpoint_of_dist (h : HasMidpoints X) {x y m : X}
    (hm : 2 * (dist x m ^ 2 + dist y m ^ 2) ≤ dist x y ^ 2) : Midpoint x y m := by
  obtain ⟨t,ht⟩ := h x y
  have he : dist t m = 0 := by nlinarith only [ht m,hm]
  intro z
  have h₁ := dist_triangle m t z
  have h₂ := dist_triangle t m z
  rw [dist_comm m t,he] at h₁
  rw [he] at h₂
  rw [show dist m z = dist t z by linarith only [h₁,h₂]]
  exact ht z

theorem diagonals {b e p u m : X} (hm : Midpoint b p m) :
    dist b p ^ 2 + dist e u ^ 2 ≤ dist b e ^ 2 + dist p e ^ 2 + dist b u ^ 2 + dist p u ^ 2 := by
  have he := dist_triangle e m u
  rw [dist_comm e m] at he
  have hs := pow_le_pow_left₀ dist_nonneg he 2
  nlinarith only [hm e,hm u,hs,sq_nonneg (dist m e - dist m u)]

theorem diagonals_share (h : HasMidpoints X) {b e p u m : X} (hm : Midpoint b p m)
    (he : dist b e ^ 2 + dist p e ^ 2 + dist b u ^ 2 + dist p u ^ 2 ≤ dist b p ^ 2 + dist e u ^ 2) :
    Midpoint e u m := by
  apply midpoint_of_dist h
  rw [dist_comm e m,dist_comm u m]
  linarith only [hm e,hm u,he]

/-- The limiting distances after the gap and tail argument in ADC §H3c. -/
theorem swap (h : HasMidpoints X) {b e p u : X} {a c : ℝ}
    (hbe : dist b e = a) (hbu : dist b u = a) (hpe : dist p e = c) (hpu : dist p u = c)
    (hbp : dist b p ^ 2 = a^2 + c^2) (heu : 2*a^2 ≤ dist e u ^ 2) :
    a ≤ c ∧ (a = c → dist e u ^ 2 = 2*a^2) := by
  obtain ⟨m,hm⟩ := h b p
  have ht := diagonals (e := e) (u := u) hm
  rw [hbe,hbu,hpe,hpu,hbp] at ht
  have hc : 0 ≤ c := hpe ▸ dist_nonneg
  refine ⟨by nlinarith only [hc,heu,ht],fun he => ?_⟩
  rw [← he] at ht
  linarith only [ht,heu]

end
end ZilberPink.Trace.Rectangle
