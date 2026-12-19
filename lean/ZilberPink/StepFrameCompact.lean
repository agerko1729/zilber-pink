import ZilberPink.StepFrameGenerator

/-!
# Compact bounds for products with matrix exponentials
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open NormedSpace
open scoped Matrix.Norms.Frobenius in
private theorem cont : Continuous (fun A : Mat r => exp A) := exp_continuous

open scoped Matrix.Norms.Elementwise

theorem exp_bound (U V : Fin r → Fin r → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ A B : Mat r, (∀ i j, ‖A i j‖ ≤ U i j) → (∀ i j, ‖B i j‖ ≤ V i j) →
      ∀ i j, ‖(A * exp B) i j‖ ≤ L := by
  let K := Metric.closedBall (0:Mat r) ‖U‖ ×ˢ Metric.closedBall (0:Mat r) ‖V‖
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have he : Continuous (fun z : Mat r × Mat r => z.1 * exp z.2) :=
    continuous_fst.mul (cont.comp continuous_snd)
  have hh (A : Mat r) (U : Fin r → Fin r → ℝ) (h : ∀ i j, ‖A i j‖ ≤ U i j) :
      A ∈ Metric.closedBall (0:Mat r) ‖U‖ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    exact ((h i j).trans (le_abs_self _)).trans ((norm_le_pi_norm (U i) j).trans (norm_le_pi_norm U i))
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn he.continuousOn
  refine ⟨max L 1,one_pos.trans_le (le_max_right _ _),fun A B ha hb i j => ?_⟩
  let M := A * exp B
  have hp : ‖M‖ ≤ L := hL (A,B) ⟨hh _ _ ha,hh _ _ hb⟩
  exact (norm_le_pi_norm (M i) j).trans ((norm_le_pi_norm M i).trans (hp.trans (le_max_left ..)))
end
end ZilberPink.Coordinates.JointCusp.StepFrame
