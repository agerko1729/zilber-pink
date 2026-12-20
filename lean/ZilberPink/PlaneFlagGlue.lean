import ZilberPink.FlagMatch
import ZilberPink.PlaneBundleFrame

/-!
# A rational choice of columns in a varying flag

At level p use the columns of B of level at least p
and the complementary columns of a fixed basis C.
-/

namespace ZilberPink.Coordinates.PlaneFlag

open Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {r : ℕ} (a : Fin r → ℤ) (p : ℤ) {B C T : Mat r}

def Upper (M : Mat r) : Prop := ∀ i j, a i < a j → M i j = 0

theorem upper_iff (hB : B.det ≠ 0) (hC : C.det ≠ 0) :
    Upper a (B⁻¹*C) ↔ ∀ p, step a B p = step a C p := by
  rw [← flagMatch_eq_zero a hB hC]
  have he (i j) : (B⁻¹*C) i j = 0 ↔ (B.adjugate * C) i j = 0 := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,mul_eq_zero]
    exact or_iff_right (inv_ne_zero hB)
  constructor
  · intro h
    funext ⟨i,j⟩
    by_cases hj : a i < a j
    · simp only [flagMatch,if_pos hj,Pi.zero_apply]; exact (he i j).mp (h i j hj)
    · simp only [flagMatch,if_neg hj,Pi.zero_apply]
  intro h i j hij
  apply (he i j).mpr
  simpa only [flagMatch,if_pos hij,Pi.zero_apply] using congrFun h (i,j)

def glue (B C : Mat r) : Mat r := fun i j => if p ≤ a j then B i j else C i j

theorem glue_self (B : Mat r) : glue a p B B = B := by ext; simp [glue]

theorem glue_mul (B C : Mat r) (hT : Upper a T) :
    glue a p B C * glue a p T 1 = glue a p (B*T) C := by
  ext i j
  by_cases hj : p ≤ a j
  · simp only [Matrix.mul_apply,glue,if_pos hj]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : p ≤ a k
    · rw [if_pos hk]
    · rw [hT k j ((lt_of_not_ge hk).trans_le hj),mul_zero,mul_zero]
  change (∑ k, glue a p B C i k * (if p ≤ a j then T k j else (1 : Mat r) k j)) = _
  simp only [if_neg hj]
  rw [← Matrix.mul_apply,mul_one]
  simp only [glue,if_neg hj]

theorem glue_mul_det (hB : B.det ≠ 0) (hC : C.det ≠ 0) (h : ∀ p, step a B p = step a C p) :
    (glue a p (B⁻¹*C) 1).det ≠ 0 := by
  have he := glue_mul a p (C⁻¹*B) 1 ((upper_iff a hB hC).mpr h)
  rw [mul_assoc,← mul_assoc B,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),
    one_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC),glue_self] at he
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at hh
  exact right_ne_zero_of_mul (hh.trans_ne one_ne_zero)

def project (B T : Mat r) : Mat r := glue a p B 0 * (glue a p B T)⁻¹

theorem project_eq (T : Mat r) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (h : ∀ p, step a B p = step a C p) : project a p B T = project a p C T := by
  have he (M) : glue a p C M = glue a p B M * glue a p (B⁻¹*C) 1 := by
    rw [glue_mul a p B M ((upper_iff a hB hC).mpr h),← mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),one_mul]
  unfold project
  rw [he,he,Matrix.mul_inv_rev,mul_assoc,← mul_assoc (glue a p (B⁻¹*C) 1),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (glue_mul_det a p hB hC h)),one_mul]

def normal (B T : Mat r) : Mat r := fun i j => (project a (a j) B T * T) i j

theorem normal_eq (T : Mat r) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (h : ∀ p, step a B p = step a C p) : normal a B T = normal a C T := by
  ext i j
  rw [normal,normal,project_eq a (a j) T hB hC h]

theorem normal_self (hB : B.det ≠ 0) : normal a B B = B := by
  ext i j
  rw [normal,project,glue_self,mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),mul_one,
    glue,if_pos le_rfl]

theorem normal_upper (hB : B.det ≠ 0) (T : Mat r) : Upper a (B⁻¹ * normal a B T) := by
  intro i j hij
  change (B⁻¹ * (project a (a j) B T * T)) i j = 0
  rw [project,mul_assoc,← mul_assoc]
  have he (k) : (B⁻¹ * glue a (a j) B 0) i k = 0 := by
    by_cases hk : a j ≤ a k
    · simp only [Matrix.mul_apply,glue,if_pos hk]
      change (B⁻¹ * B) i k = 0
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),Matrix.one_apply_ne]
      exact fun h => (hij.trans_le hk).ne (congrArg a h)
    simp only [Matrix.mul_apply,glue,if_neg hk,Matrix.zero_apply,mul_zero,Finset.sum_const_zero]
  rw [Matrix.mul_apply]
  simp only [he,zero_mul,Finset.sum_const_zero]

end
end ZilberPink.Coordinates.PlaneFlag
