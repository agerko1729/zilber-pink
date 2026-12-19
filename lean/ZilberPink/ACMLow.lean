import ZilberPink.ACJBoxes

/-!
# The initial digits of a scalar label

Reduction modulo the shorter band is the low digit map.
The least nonnegative lift is a section. Subtracting
this lift leaves the other digits unchanged.
-/

namespace ZilberPink.DyadicOrbit.Readings

noncomputable section

namespace Scalar

variable {h s : ℕ} (b : ℕ)

abbrev Copies (h b : ℕ) := Fin b → ZMod (2^h)

def low (hs : s ≤ h) : Copies h b →+ Copies s b where
  toFun x i := ZMod.castHom (pow_dvd_pow 2 hs) (ZMod (2^s)) (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def lift (h : ℕ) (x : Copies s b) : Copies h b := fun i => (x i).val

theorem low_apply (hs : s ≤ h) (x : Copies h b) (i : Fin b) : low b hs x i = ((x i).val : ZMod (2^s)) := by
  unfold low
  change ZMod.castHom (pow_dvd_pow 2 hs) (ZMod (2^s)) (x i) = _
  conv_lhs => rw [← ZMod.natCast_zmod_val (x i)]
  exact map_natCast _ _

theorem low_lift (hs : s ≤ h) : Function.RightInverse (lift b h) (low b hs) := by
  intro x
  funext i
  change ZMod.castHom (pow_dvd_pow 2 hs) (ZMod (2^s)) ((x i).val : ZMod (2^h)) = _
  rw [map_natCast,ZMod.natCast_zmod_val]

def high (hs : s ≤ h) (x : Copies h b) := x - lift b h (low b hs x)

theorem high_apply (hs : s ≤ h) (x : Copies h b) (i : Fin b) :
    (high b hs x i).val = (x i).val / 2^s * 2^s := by
  have he : high b hs x i = ((x i).val / 2^s * 2^s : ℕ) := by
    rw [high,Pi.sub_apply,lift,low_apply,ZMod.val_natCast,sub_eq_iff_eq_add,← Nat.cast_add,
      Nat.div_add_mod',ZMod.natCast_zmod_val]
  rw [he,ZMod.val_natCast_of_lt ((Nat.div_mul_le_self _ _).trans_lt (ZMod.val_lt _))]

abbrev read (h : ℕ) (L : Fin b → ℕ) : Copies h b → Copies h b := literal (fun _ => 2^h) L

theorem read_high (hs : s ≤ h) {L : Fin b → ℕ} (hd : ∀ i, 2^s ∣ L i) (x : Copies h b) :
    read b h L (high b hs x) = read b h L x := by
  funext i
  have he : (high b hs x i).val / L i = (x i).val / L i := by
    obtain ⟨n,hn⟩ := hd i
    rw [high_apply,hn,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (pow_pos (by decide) _)]
  change (((high b hs x i).val / L i * L i : ℕ) : ZMod (2^h)) = _
  rw [he]
  rfl

end Scalar

end

end ZilberPink.DyadicOrbit.Readings
