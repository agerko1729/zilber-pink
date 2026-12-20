import ZilberPink.OwnEnvelopeRank
import ZilberPink.OwnEnvelopeLine
import ZilberPink.PointExcessDirections

/-!
# Height certificates for two disjoint point tests

On the arithmetic side only the whole base is tested. On
the other side the excess must be large both on the chosen
input and on the point's own arithmetic envelope.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set CMSweep PointWitness
noncomputable section
variable {B : ModelObj} {r : ℕ} {f : ℕ → ℕ}

def Directions (f : ℕ → ℕ) (h : B.M.StableOverAlgebraics) (V : Variation B.M r) : Prop :=
  ∀ Y, PointExcess.Input False V Y → TestsSmooth V Y (drops h V Y (PointExcess.threshold f B r))

theorem rationalPointTest_iff_directions (hf : PointExcess.SmallOnRays f) :
    RationalPointTest ↔ MovingComparison (PointExcess.Directions True f) ∧ MovingComparison (Directions f) := by
  constructor
  · intro h
    have ha := (OwnEnvelope.rationalPointTest_iff hf).mp h
    refine ⟨(PointExcess.arithmeticTest_iff_directions hf).mp ha.1,?_⟩
    intro _ q hq A W _ _ _ _ _ _ _ _ Y _
    have ht : 0 < PointExcess.threshold f A W.r := by unfold PointExcess.threshold;omega
    obtain ⟨F,H,hH⟩ := PointExcess.directions_of_finite (arith:=False) (h.finiteOptima q hq W.V) Y ht
    exact ⟨F,H,fun x hx => hH x ⟨hx.1,False.elim,hx.2.1⟩⟩
  rintro ⟨ha,h⟩
  refine (OwnEnvelope.rationalPointTest_iff hf).mpr ⟨(PointExcess.arithmeticTest_iff_directions hf).mpr ha,?_⟩
  intro d q hq A W z hF hR hI h₁ h₂ h₃ h₄ Y hy
  exact not_dense_of_smooth W.V Y (fun _ hx => hx.1) (h d q hq W z hF hR hI h₁ h₂ h₃ h₄ Y hy)

def MovesOrGerm (f : ℕ → ℕ) (h : B.M.StableOverAlgebraics) (V : Variation B.M r) : Prop :=
  ∀ Y, PointExcess.Input False V Y → ∃ (F : Finset (ℕ × ℕ)) (H : ℝ),
    ∀ x ∈ PointExcess.drops False V Y (PointExcess.threshold f B r), ¬ Chow.DefinedOverAlgebraics B.M.chow {x} →
      Nonempty (B.M.ImmersedPlot Y x (Order.height Y).toNat) →
      Moves V Y F H x ∨ ∃ q : V.MarkedGraph (h.envelope (point x)), q.base 0 = x ∧
        RelationsPersist q.flagFrame ∧ V.data.a (h.envelope (point x)) - q.markingRank < PointExcess.threshold f B r

theorem rationalPointTest_iff_movesOrGerm (hf : PointExcess.SmallOnRays f) :
    RationalPointTest ↔ RationalSweep.ArithmeticTest ∧ MovingComparison (MovesOrGerm f) := by
  constructor
  · intro h
    refine ⟨((OwnEnvelope.rationalPointTest_iff hf).mp h).1,?_⟩
    intro _ q hq A W _ _ _ _ _ _ _ _ Y _
    have ht : 0 < PointExcess.threshold f A W.r := by unfold PointExcess.threshold;omega
    obtain ⟨F,H,hH⟩ := PointExcess.directions_of_finite (arith:=False) (h.finiteOptima q hq W.V) Y ht
    exact ⟨F,H,fun x hx _ hp => Or.inl (hH x hx hp)⟩
  rintro ⟨ha,h⟩
  refine (OwnEnvelope.rationalPointTest_iff_directions hf).mpr ⟨(PointExcess.arithmeticTest_iff_directions hf).mp ha,?_⟩
  intro d q hq A W z hF hR hI h₁ h₂ h₃ h₄ Y hy
  obtain ⟨F,H,hh⟩ := h d q hq W z hF hR hI h₁ h₂ h₃ h₄ Y hy
  refine ⟨F,H,fun x hx hp => ?_⟩
  have hT := hx.2.2
  have ht : ¬ Chow.DefinedOverAlgebraics A.M.chow {x} := by
    intro he
    rw [excess_of_defined _ _ he] at hT
    unfold PointExcess.threshold at hT
    omega
  rcases hh x ⟨hx.1,False.elim,hx.2.1⟩ ht hp with hv | ⟨P,he,hp',hr⟩
  · exact hv
  exact (((excess_of_relation _ _ P he hp').trans_lt hr).not_ge hT).elim

end
end ZilberPink.Coordinates.OwnEnvelope
