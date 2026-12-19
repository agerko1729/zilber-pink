import ZilberPink.YYDigits
import ZilberPink.YYCodeEntropy

/-!
# One carry per real wire in the ideal identity shear
-/

namespace ZilberPink.Entropy
noncomputable section

variable {t s : ℕ}

/-- The possible wraparound of the full sum does not change the
formula for the upper digits modulo `2^s`. -/
theorem upper_add_exists (x y : Label t s) :
    ∃ b : Fin 2, upper (x+y) = upper x + upper y + (b.val : ZMod (2^s)) := by
  obtain ⟨⟨a,i⟩,rfl⟩ := (labelEquiv t s).surjective x
  obtain ⟨⟨b,j⟩,rfl⟩ := (labelEquiv t s).surjective y
  let u : ℤ := i.val + j.val
  have hu : 0 ≤ u := by positivity
  have hlt : u < 2 * 2 ^ t := by
    have hi : (i.val : ℤ) < 2 ^ t := by exact_mod_cast i.isLt
    have hj : (j.val : ℤ) < 2 ^ t := by exact_mod_cast j.isLt
    exact (add_lt_add hi hj).trans_eq (two_mul _).symm
  let k := u / 2 ^ t
  have hk : 0 ≤ k := Int.ediv_nonneg hu (by positivity)
  have hk' : k < 2 := (Int.ediv_lt_iff_lt_mul (by positivity)).mpr hlt
  refine ⟨⟨k.toNat, by omega⟩, ?_⟩
  have he : labelEquiv t s (a,i) + labelEquiv t s (b,j) =
      ((u + ((a.val : ℤ) + b.val) * 2 ^ t : ℤ) : Label t s) := by
    change ((i.val + 2^t * a.val : ℕ) : Label t s) + ((j.val + 2^t * b.val : ℕ) : Label t s) = _
    unfold u
    push_cast
    ring
  rw [upper_labelEquiv, upper_labelEquiv, he, upper_intCast,
    Int.add_mul_ediv_right _ _ (by positivity)]
  change ((k + ((a.val : ℤ) + b.val) : ℤ) : ZMod (2^s)) = a + b + (k.toNat : ZMod (2^s))
  have h : (k.toNat : ZMod (2^s)) = (k : ZMod (2^s)) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]
  rw [h, Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm]

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

def jointReading (X Y : Ω → ι → Label t s) (x : Ω) :=
  (upperLabels (X x), upperLabels (Y x))

/-- The joint readings of the two registers before and after the
ideal shear have bounded conditional entropy in both directions.
This also covers the inverse shear by interchanging `X` and `Z`. -/
theorem identity_shear_entropy (X Y Z : Ω → ι → Label t s) (h : ∀ x, Z x = X x + Y x) :
    uniformConditional (jointReading X Y) (jointReading Z Y) ≤ Fintype.card ι * Real.log 2 ∧
    uniformConditional (jointReading Z Y) (jointReading X Y) ≤ Fintype.card ι * Real.log 2 := by
  choose c hc using fun x i => upper_add_exists (X x i) (Y x i)
  have he (x : Ω) (i : ι) : upperLabels (Z x) i = upperLabels (X x) i + upperLabels (Y x) i +
      ((c x i).val : ZMod (2^s)) := by
    rw [h]
    exact hc x i
  have hcard : Real.log (Fintype.card (ι → Fin 2)) = Fintype.card ι * Real.log 2 := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [← hcard]
  constructor
  · apply uniformConditional_le_log_card _ _ c
    intro x y hu ht
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hu
    refine Prod.ext ?_ h₂
    change upperLabels (Z x) = upperLabels (Z y)
    funext i
    rw [he,he,h₁,h₂,ht]
  · apply uniformConditional_le_log_card _ _ c
    intro x y hu ht
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hu
    refine Prod.ext ?_ h₂
    change upperLabels (X x) = upperLabels (X y)
    funext i
    have hx := congrFun h₁ i
    rw [he,he,h₂,ht] at hx
    exact add_right_cancel (add_right_cancel hx)

end
end ZilberPink.Entropy
