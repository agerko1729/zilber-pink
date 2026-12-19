import ZilberPink.StepFrameDet

/-!
# Controlling the complementary minors after independent linear combinations of rows
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

def weigh (W P : Mat r) : Mat r := fun i j =>
  if p ≤ a i then (W * P) i j else (W * (1-P)) i j

theorem mixed_eq {K P : Mat r} (h : P * K = K * select a p) (W : Mat r) :
    rows a p id (W * K) = weigh a p W P * K := by
  ext i j
  have he : (W * P * K) i j = (W * K) i j * above p (a j) := by
    rw [mul_assoc,h,← mul_assoc,select,mul_diagonal]
  by_cases hi : p ≤ a i
  · have ha : (weigh a p W P * K) i j = (W * P * K) i j := by
      simp only [Matrix.mul_apply,weigh,if_pos hi]
    rw [ha,he]
    by_cases hj : p ≤ a j <;> simp [rows,hi,hj,above]
  have ha : (weigh a p W P * K) i j = (W * (1-P) * K) i j := by
    simp only [Matrix.mul_apply,weigh,if_neg hi]
  rw [ha,mul_sub,mul_one,sub_mul,Matrix.sub_apply,he]
  by_cases hj : p ≤ a j <;> simp [rows,hi,hj,above]

def constant (r : ℕ) (C D : ℝ) : ℝ :=
  ((Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (r*D*(1+C))^r)^2

theorem mixed_sq {K P W : Mat r} (h : P * K = K * select a p)
    {C D : ℝ} (hp : ∀ i j, ‖P i j‖ ≤ C) (hw : ∀ i j, ‖W i j‖ ≤ D) :
    ‖(rows a p id (W*K)).det‖^2 ≤ constant r C D * ‖K.det‖^2 := by
  rw [mixed_eq a p h,det_mul,norm_mul,mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (det_bound ?_) 2) (sq_nonneg _)
  intro i j
  have hd := (norm_nonneg _).trans (hw i j)
  have he : weigh a p W P i j = ∑ t, W i t * extract a p (fun _ => t) P i j := by
    by_cases hi : p ≤ a i <;> simp only [weigh,Matrix.mul_apply,extract,hi,if_true,if_false]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin r, D*(1+C) := Finset.sum_le_sum fun k _ => by
      rw [norm_mul]
      exact mul_le_mul (hw _ _) (extract_bound a p _ hp _ _) (norm_nonneg _) hd
    _ = _ := by simp [mul_assoc]
end
end ZilberPink.Coordinates.JointCusp.StepFrame
