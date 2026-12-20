import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import ZilberPink.MeridianLimitTransport

/-!
# Normalizing a complex symmetric form
-/

namespace ZilberPink.Fuchsian.FrickeSpin

open Matrix Coordinates Module
noncomputable section

variable {r : ℕ} {Q T A : Mat r}

theorem exists_frame (hQ : Q.det ≠ 0) (h : Q.transpose = Q) :
    ∃ T : Mat r, T.det ≠ 0 ∧ T.transpose * Q * T = 1 := by
  let B := Matrix.toBilin' Q
  have hs : LinearMap.IsSymm B := ⟨fun x y => by
    change B x y = B y x
    simp only [B,toBilin'_apply']
    simpa only [h] using dotProduct_transpose_mulVec Q x y⟩
  letI : Invertible (2:ℂ) := invertibleOfNonzero (by norm_num)
  have hh := LinearMap.BilinForm.exists_orthogonal_basis hs
  rw [show finrank ℂ (Fin r → ℂ) = r by simp] at hh
  obtain ⟨b,hb⟩ := hh
  have hn (i) : B (b i) (b i) ≠ 0 := hb.not_isOrtho_basis_self_of_separatingLeft
    (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' Q hQ).1 i
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (B (b i) (b i))⁻¹ (by decide : 0 < 2)
  let T : Mat r := fun i j => (s j • b j) i
  have he : T.transpose * Q * T = 1 := by
    rw [mul_assoc]
    apply Matrix.ext
    intro i j
    change (s i • b i) ⬝ᵥ Q.mulVec (s j • b j) = _
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,← toBilin'_apply']
    change s i * (s j * B (b i) (b j)) = (1 : Mat r) i j
    by_cases hi : i = j
    · subst j
      rw [← mul_assoc,← pow_two,hs,inv_mul_cancel₀ (hn i),one_apply_eq]
    rw [show B (b i) (b j) = 0 from hb hi,mul_zero,mul_zero,one_apply_ne hi]
  exact ⟨T,det_ne_zero_of_left_inverse he,he⟩

def change (T A : Mat r) := T⁻¹*A*T

theorem commutes (ht : T.det ≠ 0) (A : Mat r) : T * change T A = A*T := by
  simp only [change,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht)]

theorem trace_change (ht : T.det ≠ 0) (A : Mat r) : (change T A).trace = A.trace :=
  MeridianLimit.trace_invariant.same ⟨T,ht,(commutes ht A).symm⟩

theorem change_orthogonal (ht : T.det ≠ 0) (he : T.transpose*Q*T = 1) (ha : A.transpose*Q*A = Q) :
    (change T A).transpose * change T A = 1 := by
  let X := change T A
  calc
    X.transpose*X = X.transpose*(T.transpose*Q*T)*X := by rw [he,mul_one]
    _ = (T*X).transpose*Q*(T*X) := by simp only [transpose_mul,mul_assoc]
    _ = (A*T).transpose*Q*(A*T) := by rw [commutes ht]
    _ = T.transpose*(A.transpose*Q*A)*T := by simp only [transpose_mul,mul_assoc]
    _ = 1 := by rw [ha,he]

def reframe (T : Mat r) (ht : T.det ≠ 0) : Mat r →* Mat r where
  toFun := change T
  map_one' := by rw [change,mul_one,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)]
  map_mul' _ _ := by simp only [change,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht)]

end
end ZilberPink.Fuchsian.FrickeSpin
