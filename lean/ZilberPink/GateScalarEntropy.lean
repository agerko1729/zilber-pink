import ZilberPink.GateScalarCarry
import ZilberPink.GateUniformShear

/-!
# Changing a coefficient of the shear costs bounded conditional entropy
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


open Matrix Trace
variable {D : Type} [Fintype D] [DecidableEq D] {t s : ℕ}

theorem shear_ambiguity (v w : D → Label t s) (e : D) (c : ℤ)
    (he : w e = v e + c) (ho : ∀ j ≠ e, w j = v j) :
    uniformConditional (readShear v) (readShear w) ≤ 2 * Real.log (c.natAbs+1 : ℕ) := by
  have ha (x : Labels D t s) (b : Bool) :
      shear w x (b,some e) = shear v x (b,some e) + (c : Label t s)*shear v x (b,none) := by
    change (x ᵥ* gate w) (b,some e) = (x ᵥ* gate v) (b,some e) + _ * (x ᵥ* gate v) (b,none)
    simp only [gate_act,Option.elim_some,Option.elim_none,he,mul_zero,add_zero]
    ring
  have hb (x : Labels D t s) (b : Bool) (j : Option D) (hj : j ≠ some e) :
      readShear w x (b,j) = readShear v x (b,j) := by
    change upper ((x ᵥ* gate w) (b,j)) = upper ((x ᵥ* gate v) (b,j))
    cases j with
    | none => simp [gate_act]
    | some i => simp [gate_act,ho i (by simpa using hj)]
  choose f hf using fun (x : Labels D t s) (b : Bool) =>
    upper_scalar (shear v x (b,some e)) (shear v x (b,none)) c
  have hcode (x y : Labels D t s) (hr : readShear v x = readShear v y) (hc : f x = f y) :
      readShear w x = readShear w y := by
    funext ⟨b,j⟩
    by_cases hj : j = some e
    · subst j
      have h (z : Labels D t s) : readShear w z (b,some e) =
          readShear v z (b,some e) + (c : ZMod (2^s))*readShear v z (b,none) +
          ((min 0 c + (f z b).val : ℤ) : ZMod (2^s)) := by
        change upper (shear w z (b,some e)) = _
        rw [ha]
        exact hf z b
      rw [h x,h y,hr,hc]
    rw [hb _ _ _ hj,hb _ _ _ hj,hr]
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    using uniformConditional_le_log_card _ _ f hcode

end
end ZilberPink.Entropy
