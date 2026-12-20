import ZilberPink.SpinRotateGenerator
import ZilberPink.GradingOrbit

/-!
# Skew operators commuting with a ternary Hodge grading

The three distinct weights force diagonality. The polarized pairing
forces opposite coefficients on opposite weights.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3}
local notation "ι" => algebraMap ℚ ℂ

theorem Indices.injective (J : Indices a) : Injective a := by
  intro i j he
  rcases J.cases i with rfl|rfl|rfl <;> rcases J.cases j with rfl|rfl|rfl <;>
    simp_all only [J.hi,J.hj,J.hk] <;> omega

private theorem diagonal_of_bracket (J : Indices a) (hB : B.det ≠ 0) {X : Mat 3}
    (hx : GradeProjection.bracket (grade 0 a B) X = 0) :
    ∃ d : Vec 3, X * B = B * diagonal d := by
  let A := B⁻¹ * X * B
  let d : Vec 3 := fun i => A i i
  have he : A = diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j; rw [diagonal_apply_eq]
    have hn : ((2*(a i - a j) : ℤ) : ℂ) ≠ 0 := by
      have := J.injective.ne h
      exact_mod_cast (show 2*(a i - a j) ≠ 0 by omega)
    have ht := GradeProjection.bracket_coord 0 a hB X i j
    rw [hx,map_zero,Matrix.zero_apply] at ht
    rw [diagonal_apply_ne _ h]
    exact (mul_eq_zero.mp ht.symm).resolve_left hn
  refine ⟨d,?_⟩
  rw [←he]
  simp only [A,←mul_assoc,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),one_mul]

private theorem opposite_of_skew (J : Indices a) (hB : Polarized 0 a Q B) {X : Mat 3}
    (hx : X.transpose * Q.map ι = -(Q.map ι * X)) {d : Vec 3} (he : X * B = B * diagonal d)
    {i j : Fin 3} (h : a i + a j = 0) : d i = - d j := by
  have hg : (gram Q B).det ≠ 0 := by
    have hq : (Q.map ι).det ≠ 0 := by
      change ((ι).mapMatrix Q).det ≠ 0
      rw [← RingHom.map_det,map_ne_zero]
      exact hB.nondegenerate
    rw [gram,det_mul,det_mul,det_transpose]
    exact mul_ne_zero (mul_ne_zero hB.basis hq) hB.basis
  have hn : gram Q B i j ≠ 0 := by
    intro hz
    apply hg
    apply det_eq_zero_of_row_eq_zero i
    intro k
    by_cases hk : k = j
    · rwa [hk]
    have hu := J.injective.ne hk
    exact gram_zero hB (by omega)
  have hm : diagonal d * gram Q B = -(gram Q B * diagonal d) := by
    have ht := congrArg Matrix.transpose he
    simp only [transpose_mul,diagonal_transpose] at ht
    simp only [gram,←mul_assoc,←ht]
    rw [mul_assoc B.transpose X.transpose,hx,mul_neg,neg_mul]
    simp only [mul_assoc,he]
  have hu := congrArg (fun T : Mat 3 => T i j) hm
  simp only [diagonal_mul,Matrix.neg_apply,mul_diagonal] at hu
  exact mul_right_cancel₀ hn (by linear_combination hu)

theorem skew_grade_multiple (hB : Polarized 0 a Q B) (hs : Shape a) {X : Mat 3}
    (hx : X.transpose * Q.map ι = -(Q.map ι * X))
    (hh : GradeProjection.bracket (grade 0 a B) X = 0) : ∃ t : ℂ, X = t • grade 0 a B := by
  obtain ⟨J⟩ := exists_indices hB hs
  obtain ⟨d,he⟩ := diagonal_of_bracket J hB.basis hh
  have hj := opposite_of_skew J hB hx he (show a J.j + a J.j = 0 by rw [J.hj];rfl)
  have hk := opposite_of_skew J hB hx he (show a J.k + a J.i = 0 by rw [J.hk,J.hi];rfl)
  let t := d J.i / 2
  have hd (i : Fin 3) : d i = t * ((2*a i - 0 : ℤ) : ℂ) := by
    rcases J.cases i with rfl|rfl|rfl
    · norm_num [J.hi,t]
    · norm_num [J.hj]; linear_combination hj / 2
    norm_num [J.hk,t,hk]
  have hm : diagonal d = t • diagonal (fun i => ((2*a i - 0 : ℤ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [hd]
    simp [h]
  refine ⟨t,?_⟩
  have hf := congrArg (fun A : Mat 3 => A * B⁻¹) he
  simpa only [hm,Matrix.mul_smul,Matrix.smul_mul,grade,mul_assoc,
    B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB.basis),mul_one] using hf

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
