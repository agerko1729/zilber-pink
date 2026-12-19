import ZilberPink.StepFrameRows

/-!
# An explicit lower bound for the denominator in terms of selected rows
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

theorem det_bound {P : Mat r} {C : ℝ} (h : ∀ i j, ‖P i j‖ ≤ C) :
    ‖P.det‖ ≤ (Fintype.card (Equiv.Perm (Fin r)) : ℝ) * C^r := by
  rw [Matrix.det_apply',← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  have hm : ‖∏ i, P (σ i) i‖ ≤ C^r := by
    rw [norm_prod]
    simpa only [Finset.prod_const,Finset.card_fin] using Finset.prod_le_prod
      (s := Finset.univ) (fun i _ => norm_nonneg (P (σ i) i)) (fun i _ => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> simpa [he] using hm

theorem lower_det (l : Fin r → Fin r) {K P : Mat r} (h : P * K = K * select a p)
    {C : ℝ} (hp : ∀ i j, ‖P i j‖ ≤ C) :
    ‖(rows a p l K).det‖ ≤ ((Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (1+C)^r) * ‖K.det‖ := by
  rw [rows_eq a p l h,det_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (det_bound (extract_bound a p l hp)) (norm_nonneg _)
end
end ZilberPink.Coordinates.JointCusp.StepFrame
