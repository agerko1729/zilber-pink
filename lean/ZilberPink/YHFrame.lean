import ZilberPink.YHCartan

/-!
# Invariance of the tangent norm under changes of flat marking
-/

namespace ZilberPink.Energy.Hermitian

open Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {r : ℕ}

noncomputable def pull (A : Mat r) : Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => Aᴴ * H * A
      map_add' := by intros; rw [mul_add, add_mul]
      map_smul' := by intros; rw [mul_smul_comm, smul_mul_assoc]; rfl }

theorem pull_apply (A H : Mat r) : pull A H = Aᴴ * H * A := rfl

theorem pull_mul (A B H : Mat r) : pull A (pull B H) = pull (B * A) H := by
  simp only [pull_apply, conjTranspose_mul, mul_assoc]

theorem pull_gram (A B : Mat r) : pull A (Bᴴ * B) = (B * A)ᴴ * (B * A) := by
  simp only [pull_apply, conjTranspose_mul, mul_assoc]

theorem cartanSq_pull {A H : Mat r} (ha : IsUnit A.det) (hh : H.PosDef) (M : Mat r) :
    cartanSq (pull A H) (pull A M) = cartanSq H M := by
  obtain ⟨B, hb, rfl⟩ := exists_gram hh
  have hba : IsUnit (B * A).det := by rw [det_mul]; exact hb.mul ha
  rw [pull_gram, cartanSq_gram hba, cartanSq_gram hb]
  change frobeniusSq (pull (B * A)⁻¹ (pull A M)) = frobeniusSq (pull B⁻¹ M)
  rw [pull_mul, Matrix.mul_inv_rev, ← mul_assoc, mul_nonsing_inv _ ha, one_mul]

end ZilberPink.Energy.Hermitian
