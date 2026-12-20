import ZilberPink.CuspBalanceTwist
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# The two degrees in a product of bivariate polynomials
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

open Polynomial.Bivariate

theorem swapped_coeff (P : Bivar) (i j : ℕ) : ((swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n f =>
    simp only [swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul,coeff_X_pow,coeff_monomial]
    by_cases h : n = j
    · simp [h]
    simp [h,Ne.symm h]

theorem degree_swap (P : Bivar) : (swap P).natDegree = innerDegree P := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    ext j
    rw [swapped_coeff,coeff_eq_zero_of_natDegree_lt ((degree_le_inner P j).trans_lt hi),coeff_zero]
  refine Finset.sup_le fun j _ => natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [← swapped_coeff,coeff_eq_zero_of_natDegree_lt hi,coeff_zero]

def size (P : Bivar) := P.natDegree + innerDegree P

theorem size_mul {P Q : Bivar} (hp : P ≠ 0) (hq : Q ≠ 0) : size (P*Q) = size P + size Q := by
  have h₁ : swap P ≠ 0 := fun h => hp (by rw [← swap_swap_apply P,h,map_zero])
  have h₂ : swap Q ≠ 0 := fun h => hq (by rw [← swap_swap_apply Q,h,map_zero])
  simp only [size,← degree_swap,map_mul,natDegree_mul hp hq,natDegree_mul h₁ h₂]
  omega

theorem constant_inner {P : Bivar} (hp : innerDegree P = 0) :
    ∃ p : Polynomial ℂ, P = p.map C := by
  have he := eq_C_of_natDegree_eq_zero ((degree_swap P).trans hp)
  exact ⟨(swap P).coeff 0,by rw [← swap_C,← he,swap_swap_apply]⟩
end
end ZilberPink.Schneider
