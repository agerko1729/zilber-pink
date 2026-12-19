import ZilberPink.Entropy
import Mathlib.Data.Fintype.EquivFin

/-!
# Splitting off one unread string of digits

The experiment samples every wire independently and uniformly. A bijection
splits the sample into the background and the unread low digits of one wire.
-/

namespace ZilberPink.Entropy
noncomputable section

abbrev Label (t s : ℕ) := ZMod (2 ^ (t + s))

/-- The upper `s` digits in a band of `t+s` digits. -/
def upper {t s : ℕ} (a : Label t s) : ZMod (2 ^ s) := (a.val / 2 ^ t : ℕ)

theorem upper_intCast {t s : ℕ} (z : ℤ) :
    upper (z : Label t s) = ((z / 2 ^ t : ℤ) : ZMod (2 ^ s)) := by
  let v : ℤ := (z : Label t s).val
  have h : (v : Label t s) = (z : Label t s) := by
    simp only [v, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have he : z = v + (2 ^ s * k) * 2 ^ t := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add] at hk
    linear_combination hk
  conv_rhs => rw [he, Int.add_mul_ediv_right _ _ (by positivity)]
  have hs : ((2 ^ s : ℤ) : ZMod (2 ^ s)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ s)
  rw [Int.cast_add, Int.cast_mul, hs, zero_mul, add_zero]
  dsimp only [upper, v]
  rw [show (2 : ℤ) ^ t = ((2 ^ t : ℕ) : ℤ) by norm_cast,
    ← Int.natCast_ediv, Int.cast_natCast]

/-- Assemble the high and low digits of a single label. -/
def labelEquiv (t s : ℕ) : ZMod (2 ^ s) × Fin (2 ^ t) ≃ Label t s :=
  Equiv.ofBijective (fun p => (p.2.val + 2 ^ t * p.1.val : ℕ)) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro x
      refine ⟨(upper x, ⟨x.val % 2 ^ t, Nat.mod_lt _ (by positivity)⟩), ?_⟩
      have h : x.val / 2 ^ t < 2 ^ s := by
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        rw [mul_comm, ← pow_add]
        exact x.val_lt
      simp only [upper, ZMod.val_natCast, Nat.mod_eq_of_lt h, Nat.mod_add_div,
        ZMod.natCast_zmod_val]
    · simp [Fintype.card_prod, Label, ZMod.card, pow_add, mul_comm])

theorem upper_labelEquiv (t s : ℕ) (a : ZMod (2 ^ s)) (j : Fin (2 ^ t)) :
    upper (labelEquiv t s (a, j)) = a := by
  have h : labelEquiv t s (a,j) = ((j.val + (a.val : ℤ) * 2 ^ t : ℤ) : Label t s) := by
    change ((j.val + 2 ^ t * a.val : ℕ) : Label t s) = _
    push_cast
    ring
  have hj : (j.val : ℤ) / 2 ^ t = 0 :=
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast j.isLt)
  rw [h, upper_intCast, Int.add_mul_ediv_right _ _ (by positivity), hj, zero_add,
    Int.cast_natCast, ZMod.natCast_zmod_val]

variable {ι : Type*} [DecidableEq ι] {t s : ℕ}

/-- The upper digits of wire `q` and the full labels of all other wires. -/
abbrev Background (q : ι) (t s : ℕ) :=
  ZMod (2 ^ s) × ({i : ι // i ≠ q} → Label t s)

def labelsEquiv (q : ι) (t s : ℕ) :
    Background q t s × Fin (2 ^ t) ≃ (ι → Label t s) where
  toFun p i := if h : i = q then labelEquiv t s (p.1.1, p.2) else p.1.2 ⟨i,h⟩
  invFun x := ((((labelEquiv t s).symm (x q)).1, fun i => x i.val),
    ((labelEquiv t s).symm (x q)).2)
  left_inv p := by
    rcases p with ⟨⟨a,b⟩,j⟩
    simp only [dite_true, Equiv.symm_apply_apply, Prod.mk.injEq, and_true, true_and]
    funext i
    simp [i.property]
  right_inv x := by
    funext i
    by_cases h : i = q <;> simp [h]

/-- The joint upper reading on all wires. -/
def upperLabels (x : ι → Label t s) : ι → ZMod (2 ^ s) := fun i => upper (x i)

theorem upperLabels_equiv (q : ι) (b : Background q t s) (j : Fin (2 ^ t)) :
    upperLabels (labelsEquiv q t s (b,j)) = upperLabels (labelsEquiv q t s (b,0)) := by
  funext i
  by_cases h : i = q <;> simp [upperLabels, labelsEquiv, h, upper_labelEquiv]

theorem labelsEquiv_add (q : ι) (b : Background q t s) (j : Fin (2 ^ t)) :
    labelsEquiv q t s (b,j) = labelsEquiv q t s (b,0) + Pi.single q (j.val : Label t s) := by
  funext i
  by_cases h : i = q
  · subst i
    simp [labelsEquiv, labelEquiv, add_comm]
  · simp [labelsEquiv, h]

end
end ZilberPink.Entropy
