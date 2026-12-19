import ZilberPink.RelativeLawNoLoss

/-!
# Directed distance laws and two-sided threshold comparison
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section


/-- The abstract version of the distance data in ADC §B3. -/
structure RelativeLaws (X : Type*) [PseudoMetricSpace X] where
  law : X → X → Law
  second : ∀ a b, (law a b).second = dist a b ^ 2
  reverse : ∀ a b s, (law a b).test true s = (law b a).test false s
  triangle : ∀ a b c s t,
    (law a c).test false (s+t) ≤ (law a b).test false s + (law b c).test false t

namespace RelativeLaws
variable {X : Type*} [PseudoMetricSpace X] (P : RelativeLaws X)

theorem split (a b c : X) : Law.SplitTest (P.law a c) (P.law a b) (P.law b c) := by
  intro s t _ _
  have h := P.triangle c b a t s
  rw [add_comm t s] at h
  simp only [Law.firstAbove,P.reverse]
  linarith only [h,P.triangle a b c s t]

theorem zero_bound (a b : X) : (P.law a b).test false 0 ≤ dist a b := by
  have h := (P.law a b).first_moment_le_norm
  rw [P.second,Real.sqrt_sq dist_nonneg,Law.firstAbove] at h
  have hz : 0 ≤ (P.law a b).test true 0 := MeasureTheory.integral_nonneg (fun _ => le_max_right _ _)
  linarith only [h,hz]

theorem compare (a b c d : X) (s : ℝ) :
    |(P.law a b).test false s - (P.law c d).test false s| ≤ dist a c + dist b d := by
  have h (u v x y : X) : (P.law u v).test false s ≤ (P.law x y).test false s + dist u x + dist v y := by
    have h₁ := P.triangle u x v 0 s
    have h₂ := P.triangle x y v s 0
    rw [zero_add] at h₁
    rw [add_zero] at h₂
    linarith only [h₁,h₂,P.zero_bound u x,P.zero_bound y v,dist_comm y v]
  rw [abs_le]
  constructor
  · linarith only [h c d a b,dist_comm c a,dist_comm d b]
  linarith only [h a b c d]

end RelativeLaws

end
end ZilberPink.Transport
