import ZilberPink.GradingProjectorOptima
import ZilberPink.OwnEnvelopeWitness

/-!
# Two denominator bounds equivalent to rational optimal finiteness
-/

namespace ZilberPink.Coordinates.GradingProjector

open Function Set Filter
open scoped Topology
noncomputable section

open Module Matrix
variable {r : ℕ} {B : ModelObj} {V : Variation B.M r} {Y : Subvariety B.X} {x : B.X}

open CMSweep PointExcess
variable {f : ℕ → ℕ}

def Arithmetic (f : ℕ → ℕ) (_ : B.M.StableOverAlgebraics) (W : Variation B.M r) : Prop :=
  ∀ Y, Input True W Y → Bound W Y (drops True W Y (threshold f B r))

def Loss (f : ℕ → ℕ) (hb : B.M.StableOverAlgebraics) (W : Variation B.M r) : Prop :=
  ∀ Y, Input False W Y → Bound W Y (OwnEnvelope.drops hb W Y (threshold f B r))

theorem arithmetic_iff (hf : SmallOnRays f) : RationalSweep.ArithmeticTest ↔ MovingComparison (Arithmetic f) := by
  constructor
  · intro h _ q hq A W _ _ _ _ _ _ _ _ Y _
    exact bound_of_arithmetic (h.competitors (stable_open q hq) W.V) Y (by unfold threshold;omega)
  intro h
  apply (PointExcess.arithmeticTest_iff hf).mpr
  intro d q hq A W z hF hR hI h₁ h₂ h₃ h₄ Y hy
  exact (h d q hq W z hF hR hI h₁ h₂ h₃ h₄ Y hy).nonDense (fun _ hx => hx.1)

theorem rational_iff (hf : SmallOnRays f) :
    RationalPointTest ↔ MovingComparison (Arithmetic f) ∧ MovingComparison (Loss f) := by
  constructor
  · intro h
    refine ⟨(arithmetic_iff hf).mp ((OwnEnvelope.rationalPointTest_iff hf).mp h).1,?_⟩
    intro _ q hq A W _ _ _ _ _ _ _ _ Y _
    have ht : 0 < threshold f A W.r := by unfold threshold;omega
    exact (bound_of_finite (arith:=False) (h.finiteOptima q hq W.V) Y ht).subset
      (fun _ hx => ⟨hx.1,False.elim,hx.2.1⟩)
  rintro ⟨ha,h⟩
  refine (OwnEnvelope.rationalPointTest_iff hf).mpr ⟨(arithmetic_iff hf).mpr ha,?_⟩
  intro d q hq A W z hF hR hI h₁ h₂ h₃ h₄ Y hy
  exact (h d q hq W z hF hR hI h₁ h₂ h₃ h₄ Y hy).nonDense (fun _ hx => hx.1)

end
end ZilberPink.Coordinates.GradingProjector
