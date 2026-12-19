import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Projecting polynomial coefficients by an additive map

For evaluation at a scalar, commutation with multiplication by
that scalar suffices.
-/

namespace ZilberPink.PrimeChart.ArithmeticProjection

open Polynomial

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

def move (f : R →+ R) : Polynomial R →+ Polynomial R where
  toFun p := ⟨AddMonoidAlgebra.ofCoeff (p.toFinsupp.coeff.mapRange f f.map_zero)⟩
  map_zero' := by ext i; exact f.map_zero
  map_add' p q := by ext i; exact f.map_add _ _

@[simp] theorem coeff_move (f : R →+ R) (p : Polynomial R) (i : ℕ) :
    (move f p).coeff i = f (p.coeff i) := rfl

theorem move_monomial (f : R →+ R) (i : ℕ) (a : R) :
    move f (monomial i a) = monomial i (f a) := by
  ext n
  simp only [coeff_move,coeff_monomial]
  split <;> simp

theorem move_one (f : R →+ R) (h : f 1 = 1) : move f 1 = 1 := by
  rw [show (1 : Polynomial R) = monomial 0 1 from rfl,move_monomial,h]

theorem monic_move [Nontrivial R] (f : R →+ R) (h : f 1 = 1) {p : Polynomial R} (hp : p.Monic) :
    (move f p).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one p.natDegree ?_ ?_
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by rw [coeff_move,coeff_eq_zero_of_natDegree_lt hn,map_zero]
  rw [coeff_move,show p.coeff p.natDegree = 1 from hp,h]

theorem eval₂_move (f : R →+ R) (g : S →+ S) (φ : R →+* S) (h : ∀ a, φ (f a) = g (φ a))
    (t : S) (ht : ∀ a, g (a*t) = g a*t) (p : Polynomial R) :
    (move f p).eval₂ φ t = g (p.eval₂ φ t) := by
  have hm (a : S) (i : ℕ) : g (a*t^i) = g a*t^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,← mul_assoc,ht,ih,mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,eval₂_add,eval₂_add,map_add,hp,hq]
  | monomial n a => rw [move_monomial,eval₂_monomial,eval₂_monomial,h,hm]

end
end ZilberPink.PrimeChart.ArithmeticProjection
