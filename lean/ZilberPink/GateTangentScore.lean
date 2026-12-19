import ZilberPink.GateReadingDefect
import ZilberPink.RectangleExperiment

/-!
# Half of the measured shear displacement in entropy units
-/

namespace ZilberPink.Trace

open Function Set Filter
open scoped Topology
noncomputable section


open Entropy Matrix
variable {W D : Type} [Group W] [Fintype D] [DecidableEq D] {s t : ℕ}

/-- The units here absorb the signal normalization. The squared
    displacement in signal units divides the measured square by r. -/
structure DigitMeasurement (D : Type) [Fintype D] [DecidableEq D] (e : D) (t s : ℕ) where
  X : Type
  [metric : PseudoMetricSpace X]
  A : DigitReadings D X t s e

attribute [instance] DigitMeasurement.metric

variable {e : D} (B : DigitMeasurement D e t s)

def DigitMeasurement.score (Y : Pointed W D ℤ_[2]) (a : W) : ℝ :=
  dist (B.A.full (.refl _)) (B.A.full (shear (red (t+s) ∘ (Y.row ᵥ* Y.P a))))^2 / 2

theorem DigitMeasurement.lower {X Y : Pointed W D ℤ_[2]} {c : ℤ} {a : W}
    (hc : coefficient X e a = c) (hs : 1 ≤ s) (hst : s ≤ t)
    (hne : coefficient Y e a ≠ coefficient X e a)
    (hv : (coefficient Y e a - coefficient X e a).valuation = t) :
    (3/2:ℝ)*s*Real.log 2 - 24*Real.log (c.natAbs+1 : ℕ) ≤ 2*B.score Y a := by
  obtain ⟨u,hu,hd⟩ := odd_difference hne hv (show 0 < t+s by omega)
  rw [hc,map_intCast] at hd
  have h := B.A.linear_lower (red (t+s) ∘ (Y.row ᵥ* Y.P a)) hd hu hst
  unfold DigitMeasurement.score
  linarith only [h]

end
end ZilberPink.Trace
