import ZilberPink.CauchyJetRows
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix CauchyJet
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I]

private theorem blocks_sq (u : I ⊕ I → ℂ) :
    ‖eu u‖^2 = ‖eu (u ∘ Sum.inl)‖^2 + ‖eu (u ∘ Sum.inr)‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type]
  rfl

private theorem norm_join (u v : I → ℂ) : ‖eu (Sum.elim u v)‖ ≤ ‖eu u‖ + ‖eu v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),blocks_sq]
  change ‖eu u‖^2 + ‖eu v‖^2 ≤ _
  nlinarith [mul_nonneg (norm_nonneg (eu u)) (norm_nonneg (eu v))]

variable [DecidableEq I]

theorem norm_blocks (A B C D : Matrix I I ℂ) :
    ‖fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖eu ((fromBlocks A B C D).mulVec v.ofLp)‖ ≤ _
  let u := v.ofLp ∘ Sum.inl
  let w := v.ofLp ∘ Sum.inr
  have h : ‖v‖^2 = ‖eu u‖^2 + ‖eu w‖^2 := blocks_sq v.ofLp
  have hu : ‖eu u‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [h]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hw : ‖eu w‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [h]; exact le_add_of_nonneg_left (sq_nonneg _))
  have hr (E F : Matrix I I ℂ) :
      ‖eu (E.mulVec u + F.mulVec w)‖ ≤ ‖E‖*‖v‖ + ‖F‖*‖v‖ := by
    refine (norm_add_le (eu (E.mulVec u)) (eu (F.mulVec w))).trans (add_le_add ?_ ?_)
    · exact (E.l2_opNorm_mulVec (eu u)).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
    · exact (F.l2_opNorm_mulVec (eu w)).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  rw [fromBlocks_mulVec]
  exact (norm_join _ _).trans ((add_le_add (hr A B) (hr C D)).trans_eq (by ring))

theorem norm_diagonal_le_one {A B : Matrix I I ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖fromBlocks A 0 0 B‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖eu ((fromBlocks A 0 0 B).mulVec v.ofLp)‖ ≤ 1 * ‖eu v.ofLp‖
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),fromBlocks_mulVec,zero_mulVec,
    zero_mulVec,add_zero,zero_add,blocks_sq,blocks_sq v.ofLp]
  have he (E : Matrix I I ℂ) (hE : ‖E‖ ≤ 1) (u : I → ℂ) :
      ‖eu (E.mulVec u)‖^2 ≤ ‖eu u‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((E.l2_opNorm_mulVec (eu u)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hE)) _
  exact add_le_add (he A hA _) (he B hB _)

end
end ZilberPink.CauchyGate
