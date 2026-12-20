import ZilberPink.BoundaryCMFlip
import ZilberPink.RealCMConjugates

/-! Clearing a polynomial in specified inverse coordinates of a product of affine lines. -/

namespace ZilberPink.Legendre.RealCM.Boundary

open MvPolynomial Coordinates
noncomputable section
variable {k : ℕ}

def chartPolynomial (p : Poly k) (n : Fin k → ℕ) (s : Finset (Fin k)) : Poly k :=
  ∑ a ∈ p.support, C (p.coeff a) * ∏ i, X i ^ (if i ∈ s then n i - a i else a i)

variable {p : Poly k} {n : Fin k → ℕ} {s : Finset (Fin k)} {x : Vec k}

theorem chartPolynomial_eval (hd : ∀ i ∈ s, p.degreeOf i ≤ n i) (hx : ∀ i ∈ s, x i ≠ 0) :
    eval (flip s x) (chartPolynomial p n s) = eval x p * ∏ i ∈ s, (flip s x i) ^ n i := by
  classical
  let y := flip s x
  have he (a : Fin k →₀ ℕ) (ha : a ∈ p.support) (i) :
      y i ^ (if i ∈ s then n i - a i else a i) = x i ^ a i * if i ∈ s then y i ^ n i else 1 := by
    by_cases h : i ∈ s
    · have hl := (monomial_le_degreeOf i ha).trans (hd i h)
      simp only [y,flip,h,if_true]
      rw [pow_sub₀ _ (inv_ne_zero (hx i h)) hl,inv_pow,inv_pow,inv_inv,mul_comm]
    simp only [y,flip,h,if_false,mul_one]
  change eval y _ = eval x p * ∏ i ∈ s, y i ^ n i
  rw [chartPolynomial,map_sum,eval_eq' x p,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul,eval_C,map_prod,map_pow,eval_X,he a ha,Finset.prod_mul_distrib,
    Finset.prod_ite_mem,Finset.univ_inter,mul_assoc]

theorem chartPolynomial_zero {j : Fin k} (hj : j ∈ s) (hd : p.degreeOf j < n j) (hx : x j = 0) :
    eval x (chartPolynomial p n s) = 0 := by
  simp only [chartPolynomial,map_sum,map_mul,eval_C,map_prod,map_pow,eval_X]
  refine Finset.sum_eq_zero fun a ha => mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  have h := (monomial_le_degreeOf j ha).trans_lt hd
  rw [if_pos hj,hx,zero_pow (by omega : n j - a j ≠ 0)]

end
end ZilberPink.Legendre.RealCM.Boundary
