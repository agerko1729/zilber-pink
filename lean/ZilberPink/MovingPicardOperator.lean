import ZilberPink.MovingPicardIntegral
import Mathlib.Analysis.Analytic.Constructions

/-!
# The Volterra operator of a matrix of continuous paths
-/

namespace ZilberPink.MovingPicard

open Set Filter Metric
open scoped Topology unitInterval
noncomputable section

abbrev Body (m : ℕ) := Fin m → Scalar
abbrev Coeff (m : ℕ) := Fin m → Fin m → Scalar

variable {m : ℕ}

private def integralMap (A : Coeff m) : Body m →ₗ[ℂ] Body m where
  toFun x i := integrate (∑ j, A i j * x j)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,map_add]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,mul_smul_comm,← Finset.smul_sum,map_smul,RingHom.id_apply]

private def operatorMap (m : ℕ) : Coeff m →ₗ[ℂ] Body m →ₗ[ℂ] Body m where
  toFun := integralMap
  map_add' A B := by
    apply LinearMap.ext
    intro x
    funext i
    change integrate (∑ j, (A i j + B i j) * x j) = _
    rw [show (∑ j, (A i j + B i j) * x j) = (∑ j, A i j * x j) + ∑ j, B i j * x j by
      simp only [add_mul,Finset.sum_add_distrib],map_add]
    rfl
  map_smul' c A := by
    apply LinearMap.ext
    intro x
    funext i
    change integrate (∑ j, (c • A i j) * x j) = _
    simp only [smul_mul_assoc,← Finset.smul_sum,map_smul]
    rfl

private theorem norm_operatorMap (A : Coeff m) (x : Body m) :
    ‖operatorMap m A x‖ ≤ m * ‖A‖ * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  calc
    _ ≤ ‖∑ j, A i j * x j‖ := norm_primitive_le _
    _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, ‖A‖ * ‖x‖ := Finset.sum_le_sum fun j _ => (norm_mul_le _ _).trans
      (mul_le_mul ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp [mul_assoc]

def operator (m : ℕ) : Coeff m →L[ℂ] Body m →L[ℂ] Body m :=
  (operatorMap m).mkContinuous₂ m norm_operatorMap

theorem operator_apply (A : Coeff m) (x : Body m) (i : Fin m) :
    operator m A x i = integrate (∑ j, A i j * x j) := rfl

theorem unit_of_small (A : Coeff m) (h : (m:ℝ) * ‖A‖ < 1) : IsUnit (1 - operator m A) :=
  isUnit_one_sub_of_norm_lt_one (x := operator m A) (((operator m A).opNorm_le_bound (by positivity) (norm_operatorMap A)).trans_lt h)

end
end ZilberPink.MovingPicard
