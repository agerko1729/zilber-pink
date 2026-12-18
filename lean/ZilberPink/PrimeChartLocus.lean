import ZilberPink.Base
import ZilberPink.PrimeChartDefs

/-!
# Complex points of affine prime loci

Projecting away the first coordinate takes points of the prime
locus into the locus of its contraction.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial

variable {n : ℕ}

/-- The common complex zero locus of all equations of the prime. -/
def locus (P : Spec n) : Set (Vec n) := {x | ∀ f ∈ P.asIdeal, eval x f = 0}

theorem eval_cons (z : ℂ) (x : Vec n) (p : Polynomial (MvPolynomial (Fin n) ℂ)) :
    eval (Fin.cons z x) ((finSuccEquiv ℂ n).symm p) = p.eval₂ (eval x) z := by
  rw [eval_eq_eval_mv_eval', AlgEquiv.apply_symm_apply, Polynomial.eval₂_eq_eval_map]

theorem mem_tail {P : Spec (n + 1)} {y : Vec (n + 1)} (hy : y ∈ locus P) :
    Fin.tail y ∈ locus (tail P) := by
  intro f hf
  have he := hy ((finSuccEquiv ℂ n).symm (Polynomial.C f)) hf
  rw [← Fin.cons_self_tail y, eval_cons, Polynomial.eval₂_C] at he
  exact he

end ZilberPink.PrimeChart
