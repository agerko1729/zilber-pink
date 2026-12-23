import ZilberPink.YYCarry
import ZilberPink.GateUniformShear

/-!
# Changing a coefficient of the shear costs bounded conditional entropy
-/

/-!
## A carry bound independent of the two digit widths
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


variable {s t : ℕ}

/-- An integral shear changes the upper digits by its action on them
    and a code of bounded length, even for negative coefficients. -/
theorem upper_scalar (x y : Label t s) (c : ℤ) :
    ∃ b : Fin (c.natAbs+1), upper (x + (c : Label t s)*y) =
      upper x + (c : ZMod (2^s))*upper y + ((min 0 c + b.val : ℤ) : ZMod (2^s)) := by
  obtain ⟨⟨a,i⟩,rfl⟩ := (labelEquiv t s).surjective x
  obtain ⟨⟨b,j⟩,rfl⟩ := (labelEquiv t s).surjective y
  let v := carry c (i.val:ℤ) j
  have h : min 0 c ≤ v ∧ v ≤ max 0 c :=
    carry_bounds ⟨by positivity,by exact_mod_cast i.isLt⟩ j
  let r : Fin (c.natAbs+1) := ⟨(v-min 0 c).toNat,by omega⟩
  refine ⟨r,?_⟩
  have hr : min 0 c + r.val = v := by
    change min 0 c + (v - min 0 c).toNat = v
    omega
  have he : labelEquiv t s (a,i) + (c : Label t s)*labelEquiv t s (b,j) =
      (((i.val:ℤ) + c*j.val + ((a.val:ℤ) + c*b.val)*2^t : ℤ) : Label t s) := by
    change ((i.val + 2^t * a.val : ℕ) : Label t s) +
      (c : Label t s) * ((j.val + 2^t * b.val : ℕ) : Label t s) = _
    push_cast
    ring
  rw [upper_labelEquiv,upper_labelEquiv,he,upper_intCast,
    Int.add_mul_ediv_right _ _ (by positivity),hr]
  change ((v + ((a.val : ℤ) + c*b.val) : ℤ) : ZMod (2^s)) = _
  rw [Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,add_comm]

end
end ZilberPink.Entropy

/-! ## Conditional entropy of the shear -/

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
