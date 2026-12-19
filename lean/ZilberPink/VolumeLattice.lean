import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-!
# Ordered shifts and normalized volume in the bounded part of ADC §B3
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section


/-- A lattice with a real translation action and a normalized valuation.
    Cofinality confines each pair to the bounded part. Separation of
    points of equal volume is not required. -/
structure Volume (X : Type*) [Lattice X] where
  v : X → ℝ
  mono : Monotone v
  valuation : ∀ x y, v (x ⊔ y) + v (x ⊓ y) = v x + v y
  sh : ℝ → X ≃o X
  zero : ∀ x, sh 0 x = x
  add : ∀ a b x, sh a (sh b x) = sh (a+b) x
  order : ∀ x, Monotone (fun a => sh a x)
  unit : ∀ a x, v (sh a x) = v x + a
  cover : ∀ x y, ∃ a, x ≤ sh a y

namespace Volume
variable {X : Type*} [Lattice X] (V : Volume X)

theorem increment {x y : X} (h : x ≤ y) (z : X) :
    V.v (y ⊔ z) - V.v (x ⊔ z) ≤ V.v y - V.v x := by
  linarith only [V.valuation y z,V.valuation x z,V.mono (inf_le_inf_right z h)]

def gain (x y : X) := V.v (x ⊔ y) - V.v x

theorem gain_triangle (x y z : X) : V.gain x z ≤ V.gain x y + V.gain y z := by
  have ht := V.increment (le_sup_right : y ≤ x ⊔ y) z
  have hu := V.mono (sup_le_sup_right (le_sup_left : x ≤ x ⊔ y) z)
  unfold gain
  linarith only [ht,hu]

theorem gain_shift (x y : X) (s : ℝ) : V.gain (V.sh s x) (V.sh s y) = V.gain x y := by
  unfold gain
  rw [← (V.sh s).map_sup,V.unit,V.unit]
  ring

end Volume

end
end ZilberPink.Transport
