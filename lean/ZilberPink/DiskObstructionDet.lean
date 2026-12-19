import ZilberPink.DiskObstructionCoefficients
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Degree and row bounds for elimination
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Coordinates Separation

theorem row {K : Type*} [CommRing K] (p : Polynomial K) (s : ℕ) (i j : Fin (s+(s-1))) :
    let b := sylvester p p.derivative s (s-1) i j
    b = 0 ∨ ∃ k ≤ i.val+1, b = p.coeff k ∨ b = p.coeff k * (k:K) := by
  dsimp only
  induction j using Fin.addCases with
  | left j =>
    rw [sylvester,Matrix.of_apply,Fin.addCases_left]
    split_ifs
    · exact Or.inr ⟨i.val-j.val+1,by omega,Or.inr (by rw [coeff_derivative,Nat.cast_add,Nat.cast_one])⟩
    exact Or.inl rfl
  | right j =>
    rw [sylvester,Matrix.of_apply,Fin.addCases_right]
    split_ifs
    · exact Or.inr ⟨i.val-j.val,by omega,Or.inl rfl⟩
    exact Or.inl rfl

theorem degree_det {n m k : ℕ} (M : Matrix (Fin k) (Fin k) (ZPoly n))
    (h : ∀ i j, (M i j).totalDegree ≤ m) : M.det.totalDegree ≤ k*m := by
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  refine le_trans (b:=(∏ i, M (σ i) i).totalDegree) ?_ ?_
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans
    (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h (σ i) i))

theorem degree_res {n s m : ℕ} (p : Polynomial (ZPoly n)) (hs : s ≤ m)
    (h : ∀ i, (p.coeff i).totalDegree ≤ m) :
    (p.resultant p.derivative s (s-1)).totalDegree ≤ 2*m^2 := by
  have hb : (s+(s-1))*m ≤ 2*m^2 := by
    rw [pow_two,← mul_assoc]
    gcongr
    omega
  refine (degree_det _ ?_).trans hb
  intro i j
  rcases row p s i j with e|⟨k,_,e|e⟩
  · simp [e]
  · rw [e]; exact h k
  rw [e,← map_natCast (MvPolynomial.C : ℤ →+* ZPoly n)]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simpa only [MvPolynomial.totalDegree_C,add_zero] using h k

private theorem factorial_exp (k : ℕ) : (k.factorial:ℝ) ≤ Real.exp ((k:ℝ)^2) := by
  calc
    _ ≤ (k:ℝ)^k := by exact_mod_cast k.factorial_le_pow
    _ ≤ Real.exp (k:ℝ)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (k:ℝ)]) _
    _ = _ := by rw [pow_two,Real.exp_nat_mul]

theorem row_bound {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (a : Fin k → ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ Real.exp (a i)) : ‖M.det‖ ≤ Real.exp ((k:ℝ)^2 + ∑ i, a i) := by
  rw [← Matrix.det_transpose,Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), Real.exp (∑ i, a i) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hp : ‖∏ i, M i (σ i)‖ ≤ Real.exp (∑ i, a i) := by
        rw [norm_prod,Real.exp_sum]
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i (σ i))
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e] using hp
    _ = (k.factorial:ℝ)*Real.exp (∑ i, a i) := by simp [Fintype.card_perm]
    _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right (factorial_exp k) (Real.exp_nonneg _)

end
end ZilberPink.Precision.DiskObstruction
