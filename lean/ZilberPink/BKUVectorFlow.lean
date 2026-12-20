import ZilberPink.BKUVectorVelocity
import ZilberPink.RationalLieSpace

/-!
# Evaluation of the infinitesimal row on the real exponential flow

The derivative is the same integer used in the dyadic
congruence. This uses the monomial representation before
any restriction to the group.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open ShortRows Coordinates MvPolynomial NormedSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r d : ℕ}

private theorem first_row (T : Mat r) (j : Fin (Poly.width r d)) :
    Poly.applyAt T (Poly.basis ℂ r d j) =
      ∑ i, (Poly.initial r d i:ℂ) * Poly.operator d T i j := by
  let b := Poly.basis ℂ r d
  let p := Poly.translate T (b j)
  have he : Poly.applyAt 1 p = Poly.applyAt T (b j) := by rw [Poly.evaluate,one_mul]
  change Poly.applyAt T (b j) = _
  rw [← he,← b.sum_repr p,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm,Poly.apply_basis_one]
  exact congrArg _ (Poly.coordinate_eq p i)

private theorem first_eval (T : Mat r) (v : ZVec (Poly.width r d)) :
    eval₂ (Int.castRingHom ℂ) (coordinates T) (Poly.decode ℤ r d v).val =
      ∑ i, (Poly.initial r d i:ℂ) * ∑ j, Poly.operator d T i j * (v j:ℂ) := by
  rw [← evaluation_integral]
  simp only [dotProduct,evaluation,first_row,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

private theorem deriv_exp (X : Mat r) (i j : Fin (Poly.width r d)) :
    HasDerivAt (fun t : ℝ => Poly.operator d (expFlow X t) i j) (Poly.velocity d ℂ X i j) 0 := by
  have hd : HasDerivAt (fun t : ℂ => Poly.operator d (exp (t • X)) i j) (Poly.velocity d ℂ X i j) 0 := by
    apply Poly.deriv_operator d (B := fun t : ℂ => exp (t • X)) (by simp)
    intro s t
    let p := (Matrix.entryLinearMap ℂ ℂ s t).toContinuousLinearMap
    have hf : HasDerivAt (fun z : ℂ => exp (z • X)) X 0 := by
      simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const X (0:ℂ)
    exact p.hasFDerivAt.comp_hasDerivAt 0 hf
  have he : HasDerivAt (fun t : ℂ => Poly.operator d (exp (t • X)) i j) (Poly.velocity d ℂ X i j) ((0:ℝ):ℂ) := by
    simpa only [Complex.ofReal_zero] using hd
  exact he.comp_ofReal

theorem rowRate_deriv (X : Matrix (Fin r) (Fin r) ℤ) (v : ZVec (Poly.width r d)) :
    HasDerivAt (fun t => eval₂ (Int.castRingHom ℂ) (coordinates (expFlow (X.map (Int.castRingHom ℂ)) t))
      (Poly.decode ℤ r d v).val) (rowRate X v:ℂ) 0 := by
  simp only [first_eval,rowRate,Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  have h := deriv_exp (X.map (Int.castRingHom ℂ)) i j
  rw [Poly.velocity_cast] at h
  exact h.mul_const _

end
end ZilberPink.DyadicOrbit.MatrixRows
