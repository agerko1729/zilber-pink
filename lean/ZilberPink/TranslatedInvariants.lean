import ZilberPink.CMSeparateInvariant

/-!
# Ten translated modular invariants distinguish Legendre parameters
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
namespace Translates

def off {R : Type} [CommRing R] (x y : R) : R :=
  (y-(1-x))*((1-x)*y+x)*((1-x)*y-1)*(x*y-(x-1))*(x*y-1)

def shift (x : ℂ) (i : Fin 10) := x + (i.val : ℂ)

theorem off_ne (x y : ℂ) : ∃ i, off (shift x i) (shift y i) ≠ 0 := by
  let P := off (Polynomial.C x + Polynomial.X) (Polynomial.C y + Polynomial.X)
  have hd : P.natDegree = 9 := by unfold P off; compute_degree!
  by_contra! h
  have hi : Injective (fun i : Fin 10 => (i.val : ℂ)) := Nat.cast_injective.comp Fin.val_injective
  have he (i : Fin 10) : P.eval (i.val : ℂ) = 0 := by
    simpa only [P,off,shift,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_sub,
      Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C] using h i
  have hz := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hi he (by simp [hd])
  simp [hz] at hd

def good : Set ℂ := {x | ∀ i, shift x i ≠ 0 ∧ shift x i ≠ 1}

theorem injective {x y : ℂ} (hx : x ∈ good) (hy : y ∈ good)
    (he : ∀ i, jInvariant (shift x i) = jInvariant (shift y i)) : x = y := by
  obtain ⟨i,hi⟩ := off_ne x y
  let a := shift x i
  let b := shift y i
  have ha : a^2*(1-a)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ (hx i).1) (pow_ne_zero _ (sub_ne_zero.mpr (hx i).2.symm))
  have hb : b^2*(1-b)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ (hy i).1) (pow_ne_zero _ (sub_ne_zero.mpr (hy i).2.symm))
  have h := (div_eq_div_iff hb ha).mp (show jInvariant b = jInvariant a from (he i).symm)
  have hm : (b-a)*off a b = 0 := by
    unfold off
    linear_combination h/256
  exact add_right_cancel (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hi)).symm

end Translates
end
end ZilberPink.Legendre
