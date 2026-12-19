import ZilberPink.GateScalarEntropy
import ZilberPink.RectangleMidpoint

/-!
# Lower bound from two independent single-digit subreadings
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


open Trace Rectangle

variable {X D : Type} [PseudoMetricSpace X] [Fintype D] [DecidableEq D] {t s : ℕ}

/-- Metric rules for classical readings in one space at a common
    amplitude, in entropy units. Only the distinguished digit is used. -/
structure DigitReadings (D X : Type) [Fintype D] [DecidableEq D] [PseudoMetricSpace X]
    (t s : ℕ) (e : D) where
  mids : HasMidpoints X
  full : (Labels D t s ≃ Labels D t s) → X
  part : (Labels D t s ≃ Labels D t s) → X
  normSq : ℝ
  nested : ∀ f, dist (full f) (part f) ^ 2 = normSq - s * Real.log 2
  cross : ∀ f g : Labels D t s ≃ Labels D t s, UniformSplit (upperLabels ∘ f) (readDigit e ∘ g) →
    dist (full f) (part g) ^ 2 = normSq + s * Real.log 2
  independent : ∀ f g : Labels D t s ≃ Labels D t s, UniformSplit (readDigit e ∘ f) (readDigit e ∘ g) →
    dist (part f) (part g) ^ 2 = 2 * s * Real.log 2
  ambiguity : ∀ v w, dist (full (shear v)) (full (shear w)) ≤
    Real.sqrt (uniformConditional (readShear v) (readShear w)) +
    Real.sqrt (uniformConditional (readShear w) (readShear v))

variable {e : D} (A : DigitReadings D X t s e)

/-- Applying the diagonal inequality to the two crossed pairs needs
    neither a random binning argument nor a limit over code lengths. -/
theorem DigitReadings.lower (v : D → Label t s) {u : ℤ}
    (he : v e = 2^t * (u : Label t s)) (hu : Odd u) (hst : s ≤ t) :
    2 * s * Real.log 2 ≤ dist (A.full (.refl _)) (A.full (shear v)) ^ 2 := by
  let f := Equiv.refl (Labels D t s)
  let g := shear v
  obtain ⟨hp,hq⟩ := shear_split v e he hu hst
  have h₁ := A.cross f g hp
  have h₂ := A.cross g f hq
  have h₃ := A.independent f g (hp.map (fun y => y (false,some e)))
  obtain ⟨m,hm⟩ := A.mids (A.full f) (A.part g)
  have h := diagonals (e := A.full g) (u := A.part f) hm
  rw [h₁,h₂,dist_comm (A.part g) (A.full g),dist_comm (A.part g) (A.part f),
    A.nested,A.nested,h₃] at h
  change 2 * s * Real.log 2 ≤ dist (A.full f) (A.full g)^2
  linarith only [h]

end
end ZilberPink.Entropy
