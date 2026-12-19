import ZilberPink.YYCarry

/-!
# A carry bound independent of the two digit widths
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
