import ZilberPink.StepFramePolynomial
import ZilberPink.WeilBandRay

/-!
# Testing the Weil operator and the difference between the grading and the logarithm
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix StepFrame RayDegree WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

def eigen (w : ℤ) (q : Bool) (t : ℤ) : ℂ :=
  if q then Complex.I ^ t * (star Complex.I) ^ (w-t) else (2*t-w:ℤ)

def offset (q : Bool) (N : Fin k → Mat r) (z : Vec k) : Mat r :=
  if q then 0 else generator N z

def test (w : ℤ) (a : Fin r → ℤ) (q : Bool) (B : Mat r) (N : Fin k → Mat r) (z : Vec k) : Mat r :=
  SplitAnalytic.op a B (eigen w q) - offset q N z

variable {w : ℤ} {a : Fin r → ℤ} {τ : Equiv.Perm (Fin r)} {B L : Mat r} {N : Fin k → Mat r}

theorem test_weil (z : Vec k) : test w a true B N z = torusOperator w a B Complex.I := by
  change torusOperator w a B Complex.I - 0 = _
  exact sub_zero _

theorem test_grade (z : Vec k) : test w a false B N z = grade w a B - generator N z := rfl

def probe (w : ℤ) (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (q : Bool)
    (L : Mat r) (N : Fin k → Mat r) (z : Vec k) : Mat r :=
  numerator a τ L (eigen w q) - denominator a τ L • offset q N z

theorem probe_eq (hτ : ∀ i, a (τ i) = w - a i) (hB : WeilBand.Splits w a L B) (q : Bool) (z : Vec k) :
    probe w a τ q L N z = denominator a τ L • test w a q B N z := by
  have h := numerator_eq a τ L B hτ hB.det hB.steps
    (fun j => hB.conjugate _ _ (column_in_piece a B j)) (eigen w q)
  rw [probe,h.2,test,smul_sub]
end
end ZilberPink.Coordinates.JointCusp.StripOperator
