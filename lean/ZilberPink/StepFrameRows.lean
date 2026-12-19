import ZilberPink.StepFrameProjector

/-!
# Comparing minors from the two blocks with a full determinant
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

def rows (l : Fin r → Fin r) (K : Mat r) : Mat r := fun i j =>
  if (p ≤ a i ↔ p ≤ a j) then K (l i) j else 0

def extract (l : Fin r → Fin r) (P : Mat r) : Mat r := fun i j =>
  if p ≤ a i then P (l i) j else (1-P) (l i) j

theorem rows_eq (l : Fin r → Fin r) {K P : Mat r} (h : P * K = K * select a p) :
    rows a p l K = extract a p l P * K := by
  ext i j
  have he : (P * K) (l i) j = K (l i) j * above p (a j) := by rw [h,select,mul_diagonal]
  by_cases hi : p ≤ a i
  · have ha : (extract a p l P * K) i j = (P * K) (l i) j := by
      simp only [Matrix.mul_apply,extract,if_pos hi]
    rw [ha,he]
    by_cases hj : p ≤ a j <;> simp [rows,hi,hj,above]
  have ha : (extract a p l P * K) i j = ((1-P) * K) (l i) j := by
    simp only [Matrix.mul_apply,extract,if_neg hi]
  rw [ha,sub_mul,one_mul,Matrix.sub_apply,he]
  by_cases hj : p ≤ a j <;> simp [rows,hi,hj,above]

theorem extract_bound (l : Fin r → Fin r) {P : Mat r} {C : ℝ} (h : ∀ i j, ‖P i j‖ ≤ C) :
    ∀ i j, ‖extract a p l P i j‖ ≤ 1+C := by
  intro i j
  rw [extract]
  split
  · exact (h _ _).trans (le_add_of_nonneg_left zero_le_one)
  refine (norm_sub_le _ _).trans (add_le_add ?_ (h _ _))
  by_cases hj : l i = j <;> simp [Matrix.one_apply,hj]
end
end ZilberPink.Coordinates.JointCusp.StepFrame
