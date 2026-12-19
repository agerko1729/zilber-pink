import ZilberPink.CornerStepChoose
import ZilberPink.CornerStepExtract
import ZilberPink.CornerStepProduct
import ZilberPink.StepFrameTower
import ZilberPink.StepFrameScaled

/-! # The determinant contribution of two complementary tower filtrations -/

namespace ZilberPink.Coordinates.JointCusp.Corner

open Matrix Module StepFrame Tower
noncomputable section

variable {r k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B : Mat r} {N : Fin k → Mat r} {S : FaceSystem N}
    {T : List (Index k)} {m : Fin r → Index k → ℤ} {y : Index k → ℝ}
    (P : Pick a p B) (Q : Pick a (w+1-p) B) {τ : Equiv.Perm (Fin r)} (hτ : ∀ i, a (τ i) = w-a i)
    {b : Basis (Fin r) ℂ (Vec r)} (hb : S.Adapted (T++[Finset.univ]) b m)
    (hP : S.Adapted (T++[Finset.univ]) P.c m) (hQ : S.Adapted (T++[Finset.univ]) Q.c m)
    (hy : admissible y 1 T)

include hb hy in
theorem change_sq : ‖(change b (weights m y T)).det‖^2 = ‖(basisMatrix b).det‖^2 := by
  rw [change,det_mul,norm_mul,mul_pow,diagonal_sqrt (weights m y T) (fun i => (factor_pos _ hy zero_lt_one).le)]
  rw [show (∏ i, weights m y T i) = 1 from total_product hb hy,one_mul]

include hτ hP hQ hy in
theorem chosen_product : ∏ i, chosen P Q τ (weights m y T) (weights m y T) i = factor y (degree S w a p B) T := by
  have he (i) : chosen P Q τ (weights m y T) (weights m y T) i = factor y (chosen P Q τ m m i) T := by
    by_cases hi : p ≤ a i <;> simp [chosen,weights,hi]
  simp only [he]
  refine column_sum hy _ _ fun I hI => ?_
  have hf := chosen_sum P Q τ hτ (S.chains I) (hP I hI) (hQ I hI)
  simpa only [degree,chosen,ite_apply] using hf

include hτ hP hQ hy in
theorem extract_det (hr : ∀ i, star (b i) = b i) {A M : Mat r} (he : M * A = 1) (L : Mat r) :
    let s := weights m y T
    ‖(rows a p id (Corner.extract P Q τ b s M * (change b s * matrix a τ p (A*L)))).det‖^2 =
      factor y (degree S w a p B) T * ‖(mixed P Q τ L).det‖^2 := by
  let s := weights m y T
  have hs (i) : 0 < s i := factor_pos _ hy zero_lt_one
  have ht (i) : 0 ≤ chosen P Q τ s s i := by unfold chosen; split <;> exact (hs _).le
  dsimp only
  rw [extract_rows _ _ _ _ _ hr hs he,det_mul,norm_mul,mul_pow,diagonal_sqrt _ ht,chosen_product P Q hτ hP hQ hy]

include hτ in
theorem mixed_ne {H : Mat r} {E : Matrix (Fin r) (Fin r) ℚ} (hB : B.det ≠ 0) (hH : Polarized w a E H) :
    (mixed P Q τ B).det ≠ 0 := by
  have hh := (StepFrame.polarized a τ p H hτ hH (fun _ => rfl)).1
  have he := columns_mixed P Q τ hτ (H*B⁻¹)
  rw [mul_assoc,B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB),mul_one] at he
  rw [← he,det_mul] at hh
  exact right_ne_zero_of_mul hh

end
end ZilberPink.Coordinates.JointCusp.Corner
