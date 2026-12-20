import ZilberPink.NeatTranslatePolynomial

/-!
# Selecting a good translate among forty-four arbitrary distinct offsets
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace NeatMarker

def valid : Set ℂ := {x | lam x ≠ 0 ∧ lam x ≠ 1}

variable {v : Fin 44 → ℂ}

theorem obstruction_ne (hi : Injective v) (x y : ℂ) :
    ∃ i, obstruction (x+v i) (y+v i) ≠ 0 := by
  have hd := translates_degree x y
  by_contra! h
  have he (i) : (translates x y).eval (v i) = 0 := by
    simpa only [translates,obstruction,factorOff,extra,num,den,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X,
      Polynomial.eval_C] using h i
  have hz := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi he (by simp [hd])
  simp [hz] at hd

theorem good_of_ne {x y : ℂ} (hx : x ∈ valid) (hy : y ∈ valid) (h : obstruction x y ≠ 0) :
    extra x y ≠ 0 ∧ Translates.off (lam x) (lam y) ≠ 0 := by
  obtain ⟨he,hf⟩ := mul_ne_zero_iff.mp h
  have hb : den x ≠ 0 := pow_ne_zero _ (denominator_ne hx.1)
  have hd : den y ≠ 0 := pow_ne_zero _ (denominator_ne hy.1)
  refine ⟨he,?_⟩
  change Translates.off (num x / den x) (num y / den y) ≠ 0
  rw [off_formula _ _ _ _ hb hd]
  exact div_ne_zero hf (pow_ne_zero _ (mul_ne_zero hb hd))

end NeatMarker
end
end ZilberPink.Legendre
