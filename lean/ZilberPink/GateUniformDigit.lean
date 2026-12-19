import ZilberPink.GateUniformSplit

/-!
# Exact conditional uniformity after subtracting the fixed integral coefficient
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


open Matrix

private def digitMap {s t : ℕ} (hst : s ≤ t) (u : ℤ) (a : ZMod (2^s)) (j : Fin (2^t)) :
    Fin (2^(t-s)) × ZMod (2^s) :=
  (⟨j.val / 2^s, by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← pow_add,Nat.sub_add_cancel hst]
    exact j.isLt⟩, a + (u : ZMod (2^s)) * (j.val : ZMod (2^s)))

private theorem digitMap_bijective {s t : ℕ} (hst : s ≤ t) {u : ℤ} (hu : Odd u) (a : ZMod (2^s)) :
    Bijective (digitMap hst u a) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j h
    have hdiv : i.val / 2^s = j.val / 2^s := congrArg (fun b => b.1.val) h
    have he := congrArg Prod.snd h
    unfold digitMap at he
    have hm := congrArg ZMod.val ((odd_unit hu s).mul_left_cancel (add_left_cancel he))
    simp only [ZMod.val_natCast] at hm
    apply Fin.ext
    rw [← Nat.mod_add_div i.val (2^s),hm,hdiv,Nat.mod_add_div]
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,ZMod.card,← pow_add,Nat.sub_add_cancel hst]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t s : ℕ}

/-- The original full upper reading is independent of the indicated
    transformed upper digit, which is exactly uniform. -/
theorem gate_digit_split (A : Matrix ι ι (Label t s)) (q m : ι) {u : ℤ}
    (he : A q m = 2^t * (u : Label t s)) (hu : Odd u) (hst : s ≤ t) :
    UniformSplit upperLabels (fun x => upperLabels (x ᵥ* A) m) := by
  choose z shift hz hr using gate_reading A q m (c := 0) (u := u) (by simpa using he)
  let D b := Equiv.ofBijective _ (digitMap_bijective hst hu (shift b))
  let L : (Background q t s × Fin (2^(t-s))) × ZMod (2^s) ≃ Background q t s × Fin (2^t) :=
    { toFun := fun x => (x.1.1,(D x.1.1).symm (x.1.2,x.2))
      invFun := fun p => ((p.1,(D p.1 p.2).1),(D p.1 p.2).2)
      left_inv := by rintro ⟨⟨b,j⟩,w⟩; simp
      right_inv := by rintro ⟨b,j⟩; simp }
  refine ⟨_,L.trans (labelsEquiv q t s),fun p => upperLabels (labelsEquiv q t s (p.1,0)),?_⟩
  rintro ⟨⟨b,j⟩,w⟩
  let v := (D b).symm (j,w)
  have hc : carry 0 (z b) v = 0 := by have := carry_bounds (c := 0) (hz b) v; omega
  refine ⟨upperLabels_equiv q b v,?_⟩
  change upperLabels (labelsEquiv q t s (b,v) ᵥ* A) m = w
  rw [hr,reading,hc,Int.cast_zero,add_zero]
  exact congrArg Prod.snd ((D b).apply_symm_apply (j,w))

end
end ZilberPink.Entropy
