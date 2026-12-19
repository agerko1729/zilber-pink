import ZilberPink.RectangleMidpoint

/-!
# The nonnegative defect of a candidate midpoint
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

def penalty (a b z : X) := 2*(dist a z^2 + dist b z^2) - dist a b^2

theorem penalty_swap (a b z : X) : penalty a b z = penalty b a z := by
  unfold penalty
  rw [dist_comm b a,add_comm]

theorem penalty_doubles (a b z : X) : (2*dist a z-dist a b)^2 ≤ penalty a b z := by
  have hu : |dist a z - dist a b| ≤ dist b z := by
    rw [abs_le]
    constructor
    · linarith only [dist_triangle a z b,dist_comm z b]
    · linarith only [dist_triangle a b z]
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hv
  unfold penalty
  linarith only [hv]

theorem penalty_nonneg (a b z : X) : 0 ≤ penalty a b z :=
  (sq_nonneg _).trans (penalty_doubles a b z)

def Approximates (a b : X) := ∀ ε : ℝ, 0 < ε → ∃ z : X, penalty a b z < ε

/-- Two trial points must work simultaneously for the two tests. -/
def DoubleTest (a b z w : X) := ∀ ε : ℝ, 0 < ε → ∃ u v : X,
  2*(dist u z^2 + dist v z^2) ≤ penalty a b z + ε ∧
  2*(dist u w^2 + dist v w^2) ≤ penalty a b w + ε

theorem DoubleTest.approximates {a b : X} (h : DoubleTest a b a b) : Approximates a b := by
  intro ε hε
  obtain ⟨u,v,hu,hv⟩ := h (ε/3) (by positivity)
  refine ⟨u,?_⟩
  have he := penalty_nonneg a b v
  unfold penalty at hu hv he ⊢
  rw [dist_self,dist_comm b a,dist_comm u a,dist_comm v a] at hu
  rw [dist_self,dist_comm u b,dist_comm v b] at hv
  linarith only [hu,hv,he,hε]

end
end ZilberPink.Trace.Rectangle
