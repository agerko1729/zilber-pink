import ZilberPink.QTScalar
import ZilberPink.HeightPartial

/-!
# Denominator and conjugate estimates for polynomial arithmetic
-/

namespace ZilberPink.Separation

open MvPolynomial

def ClearPoly {d : ℕ} (L : CoeffField) (N H : ℕ) (p : MvPolynomial (Fin d) ℂ) : Prop :=
  ∀ e, Clear L N H (p.coeff e)

namespace ClearPoly

variable {L : CoeffField} {N M H D d : ℕ} {p q : MvPolynomial (Fin d) ℂ}

theorem mono (hp : ClearPoly L N H p) (h : H ≤ D) : ClearPoly L N D p :=
  fun e => (hp e).mono h

theorem sum {I : Type} (s : Finset I) {f : I → MvPolynomial (Fin d) ℂ}
    (hf : ∀ i ∈ s, ClearPoly L N H (f i)) :
    ClearPoly L N (H+s.card) (∑ i ∈ s, f i) := by
  intro e
  rw [coeff_sum]
  exact Clear.sum s fun i hi => hf i hi e

theorem mul (hp : ClearPoly L N H p) (hq : ClearPoly L M D q) :
    ClearPoly L (N*M) (H+D+p.support.card) (p*q) := by
  classical
  have he : p * q = ∑ a ∈ p.support, monomial a (p.coeff a) * q := by
    rw [← Finset.sum_mul, ← p.as_sum]
  rw [he]
  apply ClearPoly.sum
  intro a _ e
  rw [coeff_monomial_mul']
  split
  · exact (hp a).mul (hq _)
  · exact Clear.zero _ _ _

theorem partialDerivative (hp : ClearPoly L N H p) (hd : p.totalDegree ≤ D) (i : Fin d) :
    ClearPoly L N (H+D) (pderiv i p) := by
  classical
  intro e
  rw [Precision.coeff_pderiv]
  let a := e + Finsupp.single i 1
  change Clear L N (H+D) (p.coeff a * (a i : ℂ))
  by_cases ha : a ∈ p.support
  · have hi : a i ≤ D := (monomial_le_degreeOf i ha).trans ((degreeOf_le_totalDegree p i).trans hd)
    simpa only [mul_one] using (hp a).mul ((Clear.natCast L (a i)).mono hi)
  rw [notMem_support_iff.mp ha,zero_mul]
  exact Clear.zero _ _ _

theorem value {x : Fin d → ℂ} {T : ℕ} (hp : ClearPoly L N H p)
    (hx : ∀ i, Clear L M D (x i)) (hd : p.totalDegree ≤ T) :
    Clear L (N*M^T) (H+D*T+p.support.card) (eval x p) := by
  rw [eval_eq]
  apply Clear.sum
  intro a ha
  have hl : (∑ i ∈ a.support, a i) ≤ T := (le_totalDegree ha).trans hd
  have hm := Clear.prod_pow a.support (fun i => a i) (fun i _ => hx i)
  exact (hp a).mul ((hm.of_dvd (pow_dvd_pow M hl)).mono (Nat.mul_le_mul_left D hl))

theorem rename {s : ℕ} (hp : ClearPoly L N H p) (e : Fin d → Fin s) :
    ClearPoly L N (H+p.support.card) (MvPolynomial.rename e p) := by
  classical
  conv_rhs => rw [p.as_sum,map_sum]
  apply ClearPoly.sum
  intro a _ j
  rw [rename_monomial,coeff_monomial]
  split
  · exact hp a
  · exact Clear.zero _ _ _

end ClearPoly
end ZilberPink.Separation
