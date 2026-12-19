import ZilberPink.TorusReal
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix

/-!
# Rotation of the weight-zero Hodge splitting

The operator with eigenvalue `z ^ (-p)` on the piece of
type `(p,-p)` is real and has determinant one. Choosing
a square root on the circle identifies each individual
operator with a Hodge torus operator. No continuous
choice of the square root is required.
-/

namespace ZilberPink.Coordinates.HodgeRotation

variable {r : ℕ} (a : Fin r → ℤ) (B : Mat r)

noncomputable def matrix (z : Circle) : Mat r :=
  B * Matrix.diagonal (fun j => (z : ℂ) ^ (-a j)) * B⁻¹

theorem continuous_matrix : Continuous (matrix a B) := by
  have hz : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hc (j) : Continuous (fun z : Circle => (z : ℂ) ^ (-a j)) :=
    hz.zpow₀ _ (fun z => Or.inl z.coe_ne_zero)
  apply continuous_pi fun i => continuous_pi fun j => ?_
  simp only [matrix, Matrix.mul_apply, Matrix.diagonal_apply]
  apply continuous_finsetSum
  intro k _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetSum
  intro l _
  apply Continuous.mul continuous_const
  split
  · exact hc _
  · exact continuous_const

variable {B} (hB : B.det ≠ 0)

include hB in
theorem one : matrix a B 1 = 1 := by
  simp [matrix, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB)]

include hB in
theorem mul (z w : Circle) : matrix a B (z * w) = matrix a B z * matrix a B w := by
  let D := fun z : Circle => Matrix.diagonal (fun j => (z : ℂ) ^ (-a j))
  have he : D (z * w) = D z * D w := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    exact mul_zpow _ _ _
  change B * D (z * w) * B⁻¹ = B * D z * B⁻¹ * (B * D w * B⁻¹)
  rw [he]
  simp only [mul_assoc]
  rw [← mul_assoc B⁻¹, B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB), one_mul]

noncomputable def action (z : Circle) : Vec r ≃ₗ[ℂ] Vec r where
  toLinearMap := (matrix a B z).mulVecLin
  invFun := (matrix a B z⁻¹).mulVec
  left_inv v := by
    change (matrix a B z⁻¹).mulVec ((matrix a B z).mulVec v) = v
    rw [Matrix.mulVec_mulVec, ← mul a hB, inv_mul_cancel, one a hB, Matrix.one_mulVec]
  right_inv v := by
    change (matrix a B z).mulVec ((matrix a B z⁻¹).mulVec v) = v
    rw [Matrix.mulVec_mulVec, ← mul a hB, mul_inv_cancel, one a hB, Matrix.one_mulVec]

theorem action_one : action a hB 1 = LinearEquiv.refl ℂ (Vec r) := by
  refine LinearEquiv.ext fun v => ?_
  change (matrix a B 1).mulVec v = v
  rw [one a hB, Matrix.one_mulVec]

theorem action_piece (z : Circle) {p : ℤ} {v : Vec r} (hv : v ∈ piece a B p) :
    action a hB z v = (z : ℂ) ^ (-p) • v := by
  apply (column_action_iff a B (matrix a B z) (fun p => (z : ℂ) ^ (-p))).mp _ p v hv
  intro i j
  rw [matrix, mul_assoc, B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB), mul_one,
    Matrix.mul_diagonal]

private theorem exists_sq (z : Circle) : ∃ w : Circle, w * w = z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨Circle.exp (t/2), by rw [← Circle.exp_add, add_halves]⟩

theorem matrix_sq (z : Circle) : matrix a B (z * z) = torusOperator 0 a B (z⁻¹ : Circle) := by
  unfold matrix torusOperator
  congr 2
  congr 1
  funext j
  rw [Circle.coe_mul, mul_zpow, zero_sub, Complex.star_def, ← Circle.coe_inv_eq_conj, inv_inv,
    Circle.coe_inv, inv_zpow']

variable {a} (hr : ∀ p v, v ∈ piece a B p → star v ∈ piece a B (0 - p))

include hB hr in
theorem matrix_real (z : Circle) : (matrix a B z).map (starRingEnd ℂ) = matrix a B z := by
  let T := matrix a B z
  let s := fun p : ℤ => (z : ℂ) ^ (-p)
  have hc (p) : star (s (0 - p)) = s p := by
    simp only [s, zero_sub, neg_neg, star_zpow₀]
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow']
  have ht : ∀ p v, v ∈ piece a B p → T.mulVec v = s p • v :=
    fun _ _ hv => action_piece a hB z hv
  have hm : ∀ p v, v ∈ piece a B p → (T.map (starRingEnd ℂ)).mulVec v = s p • v := by
    intro p v hv
    have he : star (T.mulVec (star v)) = (T.map (starRingEnd ℂ)).mulVec (star (star v)) :=
      funext fun i => (starRingEnd ℂ).map_mulVec T (star v) i
    rw [ht _ _ (hr p v hv), star_smul, hc, star_star] at he
    exact he.symm
  have hh : T.map (starRingEnd ℂ) * B = T * B := by
    ext i j
    rw [(column_action_iff a B _ s).mpr hm, (column_action_iff a B _ s).mpr ht]
  have he := congrArg (· * B⁻¹) hh
  simpa only [mul_assoc, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB), mul_one] using he

include hr in
theorem action_star (z : Circle) (v : Vec r) :
    action a hB z (star v) = star (action a hB z v) := by
  let T := matrix a B z
  have he : star (T.mulVec v) = (T.map (starRingEnd ℂ)).mulVec (star v) :=
    funext fun i => (starRingEnd ℂ).map_mulVec T v i
  rw [show T.map (starRingEnd ℂ) = T from matrix_real hB hr z] at he
  exact he.symm

include hB hr in
theorem matrix_det (z : Circle) : (matrix a B z).det = 1 := by
  obtain ⟨w, rfl⟩ := exists_sq z
  rw [mul a hB, Matrix.det_mul]
  let T := matrix a B w
  have hreal : (starRingEnd ℂ) T.det = T.det :=
    ((starRingEnd ℂ).map_det T).trans (congrArg Matrix.det (matrix_real hB hr w))
  have hn : ‖T.det‖ = 1 := by
    change ‖(matrix a B w).det‖ = 1
    rw [matrix, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB), Matrix.det_one, one_mul, Matrix.det_diagonal]
    simp [norm_prod, norm_zpow]
  change T.det * T.det = 1
  calc
    _ = T.det * (starRingEnd ℂ) T.det := by rw [hreal]
    _ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]

include hr in
theorem action_det (z : Circle) : (action a hB z).det = 1 := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  change LinearMap.det (Matrix.toLin' (matrix a B z)) = 1
  rw [LinearMap.det_toLin', matrix_det hB hr]

end ZilberPink.Coordinates.HodgeRotation
