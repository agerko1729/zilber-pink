import ZilberPink.GateUniformDigit
import ZilberPink.YYMarkedGate

/-!
# The direct and inverse level shears after integral correction
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


open Matrix Trace

variable {D : Type} [Fintype D] [DecidableEq D] {t s : ℕ}

abbrev Labels (D : Type) (t s : ℕ) := Wire D → Label t s

def gate (v : D → Label t s) : Matrix (Wire D) (Wire D) (Label t s) := 1 + shearPart v

theorem gate_act (v : D → Label t s) (x : Labels D t s) (b : Bool) (j : Option D) :
    (x ᵥ* gate v) (b,j) = x (b,j) + x (b,none) * j.elim 0 v := by
  rw [gate,vecMul_add,vecMul_one,Pi.add_apply]
  congr 1
  change (∑ i : Wire D, x i * shearPart v i (b,j)) = _
  rw [Finset.sum_eq_single (b,none)]
  · simp [shearPart]
  · intro i _ hi
    have hn : ¬ (i.1 = b ∧ i.2 = none) := fun h => hi (Prod.ext h.1 h.2)
    simp [shearPart,hn]
  · simp

def shear (v : D → Label t s) : Labels D t s ≃ Labels D t s where
  toFun x := x ᵥ* gate v
  invFun x := x ᵥ* gate (-v)
  left_inv x := by
    funext ⟨b,j⟩
    cases j <;> simp [gate_act]
  right_inv x := by
    funext ⟨b,j⟩
    cases j <;> simp [gate_act]

def readShear (v : D → Label t s) := upperLabels ∘ shear v

def readDigit (e : D) (x : Labels D t s) := upperLabels x (false,some e)

theorem shear_split (v : D → Label t s) (e : D) {u : ℤ}
    (he : v e = 2^t * (u : Label t s)) (hu : Odd u) (hst : s ≤ t) :
    UniformSplit upperLabels (readDigit e ∘ shear v) ∧ UniformSplit (readShear v) (readDigit e) := by
  have aux (w : D → Label t s) (a : ℤ) (ha : Odd a) (hw : w e = 2^t * (a : Label t s)) :
      UniformSplit upperLabels (readDigit e ∘ shear w) :=
    gate_digit_split (gate w) (false,none) (false,some e) (by simpa [gate,shearPart] using hw) ha hst
  refine ⟨aux _ _ hu he,?_⟩
  have h := (aux (-v) (-u) hu.neg (by simp [he])).pull (shear v)
  have heq : (readDigit e ∘ shear (-v)) ∘ shear v = readDigit e := by
    funext x
    change readDigit e ((shear v).symm (shear v x)) = _
    rw [Equiv.symm_apply_apply]
  rwa [heq] at h

end
end ZilberPink.Entropy
