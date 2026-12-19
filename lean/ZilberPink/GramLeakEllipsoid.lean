import ZilberPink.GramLeakComposition

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix

/-- The image of the Euclidean unit ball represented by an invertible
frame. All quantities below depend only on the associated row Gram matrix. -/
abbrev Frame (I : Type) [Fintype I] [DecidableEq I] := (Matrix I I ℂ)ˣ

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def relative (T : Matrix I J ℂ) (X : Frame J) (Y : Frame I) := (Y⁻¹).val * T * X.val

def leak (T : Matrix I J ℂ) (X : Frame J) (Y : Frame I) := logVol (relative T X Y)

theorem leak_nonneg (T : Matrix I J ℂ) (X : Frame J) (Y : Frame I) : 0 ≤ leak T X Y :=
  logVol_nonneg _

@[simp] theorem relative_one (X : Frame I) : relative 1 X X = 1 := by simp [relative]

theorem relative_mul (S : Matrix I J ℂ) (T : Matrix J K ℂ) (X : Frame K) (Y : Frame J) (Z : Frame I) :
    relative (S*T) X Z = relative S Y Z * relative T X Y := by
  simp only [relative,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Y.val,Units.mul_inv,Matrix.one_mul]

theorem leak_mul (S : Matrix I J ℂ) (T : Matrix J K ℂ) (X : Frame K) (Y : Frame J) (Z : Frame I) :
    leak (S*T) X Z ≤ leak S Y Z + leak T X Y := by
  unfold leak
  rw [relative_mul S T X Y Z]
  exact logVol_mul _ _

theorem relative_det (T : Matrix I I ℂ) (X : Frame I) : (relative T X X).det = T.det := by
  rw [relative,det_mul,det_mul,mul_right_comm,← det_mul,Units.inv_mul,det_one,one_mul]

theorem leak_inv (T : Matrix I I ℂ) (X : Frame I) (hT : T.det = 1) :
    leak T⁻¹ X X = leak T X X := by
  have he : (relative T X X)⁻¹ = relative T⁻¹ X X := by
    apply inv_eq_right_inv
    rw [← relative_mul T T⁻¹ X X X,mul_nonsing_inv _ (by simp [hT]),relative_one]
  rw [leak,← he,inverse ((relative_det T X).trans hT)]
  rfl

def gram (X : Frame I) := X.val * X.valᴴ

/-- Unnormalized join volume minus the target volume, with no
reference to a choice of coordinates for either Euclidean ball. -/
theorem leak_gram (T : Matrix I J ℂ) (X : Frame J) (Y : Frame I) :
    leak T X Y = (Real.log ‖(gram Y + T * gram X * Tᴴ).det‖ - Real.log ‖(gram Y).det‖) / 2 := by
  let W := relative T X Y
  have he : Y.val * W = T * X.val := by
    simp only [W,relative,← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]
  have hh : gram Y + T * gram X * Tᴴ = Y.val * (1 + W*Wᴴ) * Y.valᴴ := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,← Matrix.mul_assoc Y.val W,
      Matrix.mul_assoc (Y.val*W),← conjTranspose_mul,he,conjTranspose_mul]
    simp only [gram,Matrix.mul_assoc]
  have hd : ‖(gram Y + T*gram X*Tᴴ).det‖ = ‖(gram Y).det‖ * mass W := by
    rw [hh,det_mul,det_mul,mul_right_comm,← det_mul,norm_mul]
    rfl
  have hn : ‖(gram Y).det‖ ≠ 0 := by
    rw [norm_ne_zero_iff,gram,det_mul,det_conjTranspose]
    have hy := ((isUnit_iff_isUnit_det _).mp Y.isUnit).ne_zero
    exact mul_ne_zero hy (star_ne_zero.mpr hy)
  rw [hd,Real.log_mul hn (mass_pos W).ne',add_sub_cancel_left]
  rfl

end
end ZilberPink.GramLeak
