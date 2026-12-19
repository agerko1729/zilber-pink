import ZilberPink.ACAWitness
import ZilberPink.ACDModel

/-!
# The untwisted linear tensor test

Zeroing the rows of nonnegative weight gives a holomorphic
family of operators in any holomorphic untwisted frame.
-/

namespace ZilberPink.Coordinates.Tensor

open WeightDescent
open scoped Matrix.Norms.Elementwise

variable {m k r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {u : Space (Word r m k)}

noncomputable def negativeMatrix (m k : ℕ) (w : ℤ) (a : Fin r → ℤ) (B : Mat r) :
    Matrix (Word r m k) (Word r m k) ℂ :=
  fun s t => if weight w a s < 0 then rho m k B.adjugate s t else 0

noncomputable def negativeTest (m k : ℕ) (w : ℤ) (a : Fin r → ℤ) (B : Mat r) :
    Space (Word r m k) →L[ℂ] Space (Word r m k) :=
  LinearMap.toContinuousLinearMap (negativeMatrix m k w a B).mulVecLin

theorem negativeTest_eq_zero : negativeTest m k w a B u = 0 ↔
    ∀ s, weight w a s < 0 → (rho m k B.adjugate).mulVec u s = 0 := by
  have he (s) : negativeTest m k w a B u s =
      if weight w a s < 0 then (rho m k B.adjugate).mulVec u s else 0 := by
    change (∑ t, negativeMatrix m k w a B s t * u t) = _
    by_cases h : weight w a s < 0
    · simp only [negativeMatrix,if_pos h]
      rfl
    simp only [negativeMatrix,if_neg h,zero_mul,Finset.sum_const_zero]
  constructor
  · intro h s hs
    simpa only [he,if_pos hs,Pi.zero_apply] using congrFun h s
  intro h
  ext s
  rw [he]
  split
  · exact h _ (by assumption)
  · rfl

private theorem analytic_of_form {F : ℂ → ℂ → ℂ} (h : LogPolynomial.Form F) :
    AnalyticAt ℂ (fun t => F t 0) 0 := by
  obtain ⟨p,hp⟩ := h
  have he (t : ℂ) : F t 0 = (p.coeff 0).val t := by
    rw [← hp]
    change Polynomial.eval₂ _ 0 p = _
    rw [Polynomial.eval₂_at_zero]
    rfl
  simp_rw [he]
  exact (p.coeff 0).property

theorem analytic_negativeTest (m k : ℕ) (w : ℤ) (a : Fin r → ℤ) {H : ℂ → Mat r}
    (h : ∀ i j, AnalyticAt ℂ (fun t => H t i j) 0) :
    AnalyticAt ℂ (fun t => negativeTest m k w a (H t)) 0 := by
  classical
  have ha := (LogPolynomial.Frame.analytic h).adjugate
  let K := Word r m k
  have hT : AnalyticAt ℂ (fun t => negativeMatrix m k w a (H t)) 0 := by
    refine analyticAt_pi_iff.mpr fun s => analyticAt_pi_iff.mpr fun t => ?_
    unfold negativeMatrix
    split
    · exact analytic_of_form (ha.rho s t)
    · exact analyticAt_const
  let T : Matrix K K ℂ →ₗ[ℂ] (Space K →L[ℂ] Space K) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  exact ((LinearMap.toContinuousLinearMap T).analyticAt _).comp hT

theorem negativeTest_twist (T : Mat r) (h : negativeTest m k w a B u = 0) :
    negativeTest m k w a (T * B) ((rho m k T).mulVec u) = 0 := by
  have he : (T * B).adjugate * T = (T.det • (1 : Mat r)) * B.adjugate := by
    rw [Matrix.adjugate_mul_distrib,mul_assoc,Matrix.adjugate_mul,mul_smul_comm,mul_one,smul_mul_assoc,one_mul]
  refine negativeTest_eq_zero.mpr fun s hs => ?_
  rw [Matrix.mulVec_mulVec,← rho_mul,he,rho_mul,← Matrix.mulVec_mulVec,rho_scalar,Matrix.mulVec_diagonal,
    negativeTest_eq_zero.mp h s hs,mul_zero]

end ZilberPink.Coordinates.Tensor
