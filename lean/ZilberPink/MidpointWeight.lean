import ZilberPink.MidpointPenalty

/-!
# An inequality continuous in all four points
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

/-- At a zero of the penalty the limit as t tends to zero
    recovers the exact midpoint inequality. -/
def WeightedTest (a b : X) := ∀ (z w : X) (t : ℝ), 0 < t →
  4*t*dist z w^2 ≤ (1+t)*(penalty a b z + t*penalty a b w)

private theorem weighted_triangle (x z w : X) {t : ℝ} (ht : 0 < t) :
    t*dist z w^2 ≤ (1+t)*(dist x z^2 + t*dist x w^2) := by
  have hu := dist_triangle z x w
  rw [dist_comm z x] at hu
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hu 2) ht.le
  linarith only [hs,sq_nonneg (dist x z - t*dist x w)]

theorem DoubleTest.weight {a b z w : X} (h : DoubleTest a b z w) {t : ℝ} (ht : 0 < t) :
    4*t*dist z w^2 ≤ (1+t)*(penalty a b z + t*penalty a b w) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε/(1+t)^2
  obtain ⟨u,v,hu,hv⟩ := h δ (by unfold δ; positivity)
  have he : δ*(1+t)^2 = ε := div_mul_cancel₀ _ (by positivity)
  have ht' : 0 ≤ 1+t := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hu ht'
  have h₂ := mul_le_mul_of_nonneg_left hv (mul_nonneg ht' ht.le)
  linarith only [weighted_triangle u z w ht,weighted_triangle v z w ht,h₁,h₂,he]

theorem WeightedTest.midpoint {a b z : X} (h : WeightedTest a b) (hz : penalty a b z = 0) :
    Midpoint a b z := by
  intro w
  have hu : 4 * dist z w^2 ≤ penalty a b w := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let t := ε/(1+penalty a b w)
    have hpos : 0 < 1+penalty a b w := by linarith only [penalty_nonneg a b w]
    have ht : 0 < t := div_pos hε hpos
    have he : t*(1+penalty a b w) = ε := div_mul_cancel₀ _ hpos.ne'
    have hw := h z w t ht
    rw [hz,zero_add] at hw
    have hh : 4*dist z w^2 ≤ (1+t)*penalty a b w := by
      apply le_of_mul_le_mul_left _ ht
      linarith only [hw]
    linarith only [hh,ht,he]
  unfold penalty at hu
  linarith only [hu]

end
end ZilberPink.Trace.Rectangle
