import ZilberPink.ReadingProjection
import ZilberPink.GateTangentScore

/-!
# Constructing the measured shear in the rescaled space of a reading apartment
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section

open Trace Rectangle HasMidpoints
variable {D X : Type} [Fintype D] [DecidableEq D] [MetricSpace X] {t s : ℕ}

abbrev Upper (D : Type) (s : ℕ) := Wire D → ZMod (2^s)

theorem full_balanced (f : Labels D t s ≃ Labels D t s) : Balanced (upperLabels ∘ f) :=
  (show Balanced (upperLabels (ι := Wire D) (t := t) (s := s)) from
    fun a b => (mass_upperLabels a).trans (mass_upperLabels b).symm).pull f

theorem digit_balanced (e : D) (f : Labels D t s ≃ Labels D t s) : Balanced (readDigit e ∘ f) :=
  ((full_balanced f).relabel (Equiv.funSplitAt (false,some e) (ZMod (2^s)))).fst

namespace ReadingPlanes
variable (R : ReadingPlanes (Labels D t s) X)

def ShearBound : Prop := ∀ v w : D → Label t s, dist (R.read (readShear v)) (R.read (readShear w)) ≤
    Real.sqrt (uniformConditional (readShear v) (readShear w)) +
    Real.sqrt (uniformConditional (readShear w) (readShear v))

/-- The underlying metric space is the ambient pointed ultralimit of
    the dyadic rescalings, so it has midpoints. -/
def measured (e : D) (hb : R.ShearBound) : DigitMeasurement D e t s where
  X := (zoom R.a).Point
  A := {
    mids := R.H.zoom_midpoints R.a
    full := fun f => R.ray (upperLabels ∘ f)
    part := fun f => R.ray (readDigit e ∘ f)
    normSq := Real.log (Fintype.card (Upper D s))
    nested := fun f => by
      have h := R.nested (Equiv.funSplitAt (false,some e) (ZMod (2^s))) (full_balanced f)
      rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
      exact h
    cross := fun f g h => by
      rw [R.independent (full_balanced f) h,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    independent := fun f g h => by
      rw [R.independent (digit_balanced e f) h,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      ring
    ambiguity := fun v w => (R.H.log_dist R.a _ _).trans (hb v w) }

end ReadingPlanes

end
end ZilberPink.Entropy
