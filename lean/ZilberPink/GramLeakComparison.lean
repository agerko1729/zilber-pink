import ZilberPink.GramLeakShort

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Compare the action of an invertible ideal with a determinant-one
approximation. The inverse estimate is what controls the movement
of the ideal. -/
theorem comparison {T : Matrix I I ℂ} (hT : T.det = 1) (P X : Frame I) {E : ℝ}
    (hf : positive (relative T X (P*X)) ≤ E)
    (hr : positive (relative T⁻¹ (P*X) X) ≤ E) :
    |leak P.val X X - leak T X X| ≤ E + Fintype.card I * Real.log 2/2 := by
  let Y := P*X
  have h₁ : relative T X X = relative P.val X X * relative T X Y := by
    have he : relative P.val X X = relative 1 Y X := by simp [relative,Y,mul_assoc]
    rw [he,← relative_mul,one_mul]
  have h₂ : relative P.val X X = relative T X X * relative T⁻¹ Y X := by
    rw [← relative_mul,mul_nonsing_inv _ (by simp [hT])]
    simp [relative,Y,mul_assoc]
  have h₃ := logVol_mul (relative P.val X X) (relative T X Y)
  have h₄ := logVol_mul (relative T X X) (relative T⁻¹ Y X)
  rw [← h₁] at h₃
  rw [← h₂] at h₄
  have h₅ := logVol_le_positive (relative T X Y)
  have h₆ := logVol_le_positive (relative T⁻¹ Y X)
  change positive (relative T X Y) ≤ E at hf
  change positive (relative T⁻¹ Y X) ≤ E at hr
  unfold leak
  rw [abs_le]
  constructor <;> linarith only [hf,hr,h₃,h₄,h₅,h₆]

end
end ZilberPink.GramLeak
