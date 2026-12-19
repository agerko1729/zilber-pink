import ZilberPink.RectangleNested
import ZilberPink.YARectangle

/-!
# The scalar inputs required from the two packets after selection
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

open Transport

variable {I : Type} {l : Filter I} {r : I → ℝ} {s : I → ℕ} {entropy : I → ℝ}

/-- The two nested readings take place in the limiting spaces. The reference
    observation need only dominate its tangent distance. The comparison state
    must have zero main displacement. Common corrections may depend on i. -/
structure Experiment (l : Filter I) (r : I → ℝ) (s : I → ℕ) (entropy : I → ℝ) where
  M : ℕ → Mesh
  P : I → Segments
  Q : I → Segments
  C : I → ℝ
  exhaust : Exhausts M
  agreement : VolumeAgreement l M P Q
  tailsP : ∀ b, SmallTails l fun i => (P i).endpoints b
  tailsQ : ∀ b, SmallTails l fun i => (Q i).endpoints b
  midP : SmallTails l fun i => (P i).midpoints
  midQ : SmallTails l fun i => (Q i).midpoints
  d : ℝ
  positive : 0 < d
  a : ℝ
  D : ℝ
  R : ℝ
  R' : ℝ
  reference : Nested a (1+4*d) 2 D R
  comparison : Nested a (1+4*d) 2 0 R'
  main : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, 2 * entropy i / r i ≤ D + ε
  external : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, a^2/d ≤ (s i : ℝ) / r i * Real.log 2 + ε
  tangent : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, R ≤ (P i).midpoints.second - C i + ε
  calibrated : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, (Q i).midpoints.second - C i ≤ R' + ε

theorem Experiment.bounds (e : Experiment l r s entropy) : RectangleBounds l r s entropy := by
  let H := 1+4*e.d
  have hh : 1 < H := by unfold H; linarith only [e.positive]
  have hj : (1:ℝ) < 2 := one_lt_two
  let A := (H^2+2^2)*e.a^2
  have hl : e.D ≤ e.R - A := e.reference.lower hh hj
  have hu : e.R' - A ≤ e.a^2/e.d := by
    have he : 2^2*e.a^2/(H-1) = e.a^2/e.d := by
      unfold H
      rw [add_sub_cancel_left]
      norm_num
      exact mul_div_mul_left _ _ (by norm_num)
    rw [← he]
    exact e.comparison.upper hh hj
  refine ⟨e.M,e.P,e.Q,fun i => e.C i + A,e.exhaust,e.agreement,e.tailsP,e.tailsQ,e.midP,e.midQ,?_,?_⟩
  · intro ε hε
    filter_upwards [e.main _ (half_pos hε),e.tangent _ (half_pos hε)] with i h₁ h₂
    linarith only [hl,h₁,h₂]
  intro ε hε
  filter_upwards [e.external _ (half_pos hε),e.calibrated _ (half_pos hε)] with i h₁ h₂
  linarith only [hu,h₁,h₂]

end
end ZilberPink.Trace.Rectangle
