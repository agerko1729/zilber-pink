import ZilberPink.NeatTranslateChoice

/-!
# Recovering the scalar from its translated modular invariants
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace NeatMarker

def J (x : ℂ) := jInvariant (lam x)

private theorem agree {a b : ℂ} (hx : a ≠ 0 ∧ a ≠ 1) (hy : b ≠ 0 ∧ b ≠ 1)
    (he : jInvariant a = jInvariant b) (hi : Translates.off a b ≠ 0) : b = a := by
  have ha : a^2*(1-a)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx.1) (pow_ne_zero _ (sub_ne_zero.mpr hx.2.symm))
  have hb : b^2*(1-b)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hy.1) (pow_ne_zero _ (sub_ne_zero.mpr hy.2.symm))
  have h := (div_eq_div_iff hb ha).mp (show jInvariant b = jInvariant a from he.symm)
  have hm : (b-a)*Translates.off a b = 0 := by
    unfold Translates.off
    linear_combination h/256
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hi)

theorem injective {v : Fin 44 → ℂ} (hi : Injective v) {x y : ℂ}
    (hx : ∀ i, x+v i ∈ valid) (hy : ∀ i, y+v i ∈ valid)
    (he : ∀ i, J (x+v i) = J (y+v i)) : x = y := by
  obtain ⟨i,h⟩ := obstruction_ne hi x y
  obtain ⟨hd,hf⟩ := good_of_ne (hx i) (hy i) h
  have hh := difference (hx i).1 (hy i).1
  rw [agree (hx i) (hy i) (he i) hf,sub_self] at hh
  by_contra hn
  have hne : y+v i ≠ x+v i := fun h => hn (add_right_cancel h.symm)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)) hd)
    (mul_ne_zero (pow_ne_zero _ (denominator_ne (hx i).1)) (pow_ne_zero _ (denominator_ne (hy i).1))) hh.symm

end NeatMarker
end
end ZilberPink.Legendre
