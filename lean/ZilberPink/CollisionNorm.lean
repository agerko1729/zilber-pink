import ZilberPink.ACHTestBound

/-! # The inverse change of coordinates bounds the determinant weight -/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Plucker

noncomputable section

variable {r k : ℕ} {A U B : Mat r} {C : ℝ}

private theorem power_bound (hC : 0 ≤ C) (h : ∀ i j, ‖A i j‖ ≤ C) (v : Rows r k → ℂ) :
    ‖(power k A).mulVec v‖ ≤ (Fintype.card (Rows r k):ℝ) * C^k * ‖v‖ := by
  have hh (i j : Rows r k) : ‖power k A i j‖ ≤ C^k := by
    rw [power,norm_prod]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun s _ => norm_nonneg _) (fun s _ => h (i s) (j s))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  calc
    _ ≤ ∑ j, ‖power k A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Rows r k, C^k * ‖v‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hh i j) (norm_le_pi_norm v j) (norm_nonneg _) (pow_nonneg hC _)
    _ = _ := by simp [mul_assoc]

theorem exists_value_bound (w : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (L : ℤ) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v : Rows r k → ℂ, value w Q L v ≤ D * ‖v‖^2 := by
  let T := (power k (formMatrix Q)).mulVecLin.toContinuousLinearMap
  refine ⟨(Fintype.card (Rows r k):ℝ) * ‖T‖,by positivity,fun v => ?_⟩
  calc
    _ ≤ ‖twist w k L * (star v ⬝ᵥ T v)‖ := Complex.re_le_norm _
    _ = ‖∑ j, star (v j) * T v j‖ := by rw [norm_mul,twist,norm_zpow,Complex.norm_I,_root_.one_zpow,one_mul];rfl
    _ ≤ ∑ j, ‖star (v j) * T v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Rows r k, ‖v‖ * (‖T‖*‖v‖) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul,norm_star]
      exact mul_le_mul (norm_le_pi_norm v j) ((norm_le_pi_norm (T v) j).trans (T.le_opNorm v))
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

theorem inverse_wedge_bound (e : Rows r k) (hd : U.det ≠ 0) (hC : 0 ≤ C)
    (h : ∀ i j, ‖U⁻¹ i j‖ ≤ C) :
    ‖wedge e B‖ ≤ (Fintype.card (Rows r k):ℝ) * C^k * ‖wedge e (U*B)‖ := by
  have hh := power_bound hC h (wedge e (U*B))
  rwa [← wedge_mul,← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mul] at hh

end
end ZilberPink.Coordinates.HodgeMinors
