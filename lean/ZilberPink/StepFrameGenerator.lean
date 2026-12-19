import ZilberPink.StepFrameChange

/-!
# The scaled infinitesimal logarithm stays bounded on the entire strip
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open Module Tower
variable {k : ℕ} {N : Fin k → Mat r} {D : FaceSystem N}
  {b c : Basis (Fin r) ℂ (Vec r)} {T : List (Index k)} {m : Fin r → Index k → ℤ}
  (hb : D.Adapted (T ++ [Finset.univ]) b m) (hc : D.Adapted (T ++ [Finset.univ]) c m)
  {y : Index k → ℝ} (hy : admissible y 1 T)

include hb hc hy

theorem generator_bound (hn : Logs N) (ht : T.Pairwise (· ⊆ ·)) {z : Vec k} {R : ℝ} (h : wide z y T R)
    (i j : Fin r) :
    ‖transfer b c (weights m y T) (generator N z) i j‖ ≤
      ∑ t, (|R| + 1) * ‖c.coord i ((N t).mulVec (b j))‖ := by
  let s := weights m y T
  have he : transfer b c s (generator N z) = ∑ t, z t • transfer b c s (N t) := by
    simp only [transfer,generator,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  change ‖transfer b c s (generator N z) i j‖ ≤ _
  rw [he,Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [Matrix.smul_apply,norm_smul]
  calc
    _ ≤ (|R| + 1) * height y T t * ‖transfer b c s (N t) i j‖ :=
      mul_le_mul_of_nonneg_right (h.norm hy t) (norm_nonneg _)
    _ = (|R| + 1) * (‖transfer b c s (N t) i j‖ * height y T t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_log hb hc hy hn ht t i j) (by positivity)
end
end ZilberPink.Coordinates.JointCusp.StepFrame
