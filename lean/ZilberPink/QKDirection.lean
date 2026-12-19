import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Lines preserving the total degree

The top homogeneous part is nonzero on some direction
with nonzero zeroth coordinate.
-/

namespace ZilberPink.Separation.Nilpotence

open MvPolynomial

noncomputable section

variable {n : ℕ}

def along (x : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (x i) * Polynomial.X

private lemma along_monomial (x : Fin n → ℂ) (m : Fin n →₀ ℕ) (a : ℂ) :
    along x (monomial m a) =
      Polynomial.C (eval x (monomial m a)) * Polynomial.X ^ m.degree := by
  classical
  rw [along, aeval_monomial, eval_monomial, map_mul]
  simp only [Finsupp.prod, Finsupp.degree_apply, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_prod, map_pow, mul_assoc, Polynomial.algebraMap_eq]

private lemma coeff_along (x : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    (along x p).coeff k = eval x (homogeneousComponent k p) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  rw [along_monomial, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm (a := k)]

lemma exists_direction {p : MvPolynomial (Fin (n+1)) ℂ} (hp : p ≠ 0) :
    ∃ x : Fin (n+1) → ℂ, x 0 ≠ 0 ∧ (along x p).coeff p.totalDegree ≠ 0 := by
  classical
  obtain ⟨m, hm, hd⟩ := p.support.exists_mem_eq_sup (support_nonempty.mpr hp)
    (fun m : Fin (n+1) →₀ ℕ => m.degree)
  have hdeg : m.degree = p.totalDegree := hd.symm
  have ht : homogeneousComponent p.totalDegree p ≠ 0 := by
    intro he
    have := congrArg (coeff m) he
    rw [coeff_homogeneousComponent, if_pos hdeg, coeff_zero] at this
    exact (mem_support_iff.mp hm) this
  by_contra! h
  apply mul_ne_zero (X_ne_zero (R := ℂ) (0 : Fin (n+1))) ht
  apply MvPolynomial.funext
  intro x
  rw [map_mul, eval_X, map_zero, ← coeff_along]
  by_cases hx : x 0 = 0
  · rw [hx, zero_mul]
  · rw [h x hx, mul_zero]

lemma degree_aeval_le (u : Fin n → MvPolynomial (Fin n) ℂ)
    (hu : ∀ i, (u i).totalDegree ≤ 1) (p : MvPolynomial (Fin n) ℂ) :
    (aeval u p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hm))
  intro i _
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hu i)

end

end ZilberPink.Separation.Nilpotence
