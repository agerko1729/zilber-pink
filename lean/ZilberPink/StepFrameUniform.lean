import ZilberPink.StepFrameCompact

/-!
# Uniform action of the monodromy exponential in two adapted frames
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

open NormedSpace
open scoped Matrix.Norms.Elementwise

include hb hc in
theorem uniform_transfer (hn : Logs N) (ht : T.Pairwise (· ⊆ ·)) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ y, admissible y 1 T → ∀ z, wide z y T R →
      ∀ i j, ‖transfer b c (weights m y T) (action N z) i j‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := exp_bound (fun i j => ‖c.coord i (b j)‖)
    (fun i j => ∑ t, (|R|+1)*‖b.coord i ((N t).mulVec (b j))‖)
  refine ⟨K,hK,fun y hy z hz => ?_⟩
  let s := weights m y T
  have hd := isUnit_iff_ne_zero.mpr (change_det b s fun i => factor_pos _ hy zero_lt_one)
  have he : transfer b c s (action N z) = transfer b c s 1 * exp (transfer b b s (generator N z)) := by
    rw [transfer,transfer,transfer,exp_conj _ _ ((isUnit_iff_isUnit_det _).mpr hd),mul_one,action]
    simp only [← mul_assoc,nonsing_inv_mul_cancel_right _ _ hd]
  rw [he]
  exact h _ _ (change_bound hb hc hy) (generator_bound hb hb hy hn ht hz)
end
end ZilberPink.Coordinates.JointCusp.StepFrame
