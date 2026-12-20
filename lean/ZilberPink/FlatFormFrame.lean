import ZilberPink.ACXInverse
import ZilberPink.PlaneConjugateScale
import ZilberPink.DetectorPairing

/-!
# The bilinear form in a solution frame and its dual equation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FlatForm

open Matrix LogDegree AffineLine
variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {z : ℂ}

def transform (M Q : Mat r) := (M⁻¹).transpose * Q * M⁻¹

theorem transform_eq (M Q : Mat r) (hM : M.det ≠ 0) :
    M.transpose * transform M Q * M = Q := by
  rw [transform,← mul_assoc,← mul_assoc,← transpose_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),
    transpose_one,one_mul,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),mul_one]

theorem transform_unique (M Q B : Mat r) (hM : M.det ≠ 0) (he : M.transpose * B * M = Q) :
    B = transform M Q := by
  rw [← he,transform,← mul_assoc,← mul_assoc,← transpose_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
    transpose_one,one_mul,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),mul_one]

theorem transform_mul (M L Q : Mat r) (hL : L.det ≠ 0) :
    transform (M * L) (L.transpose * Q * L) = transform M Q := by
  have he := transform_unique L _ Q hL rfl
  change Q = (L⁻¹).transpose * (L.transpose * Q * L) * L⁻¹ at he
  simp only [transform,Matrix.mul_inv_rev,transpose_mul]
  conv_rhs => rw [he]
  simp only [mul_assoc]

def dual (A : ℂ → Mat r) := fun z => -(A z).transpose

theorem dual_fitted (h : Fitted P A d) : Fitted P (dual A) (-d) := by
  intro i j
  obtain ⟨q,hq,hd⟩ := h j i
  refine ⟨-q,fun t ht => ?_,fun hn => ?_⟩
  · simp only [Polynomial.eval_neg,hq t ht,dual,Matrix.neg_apply,transpose_apply,mul_neg]
  have he := hd (neg_ne_zero.mp hn)
  simp only [Polynomial.natDegree_neg,Pi.neg_apply]
  omega

theorem derivative {M : ℂ → Mat r} (Q : Mat r) (hM : HasDerivAt M (A z * M z) z) (hn : (M z).det ≠ 0) :
    HasDerivAt (fun t => transform (M t) Q) (dual A z * transform (M z) Q - transform (M z) Q * A z) z := by
  let X := (M z)⁻¹
  have hi : HasDerivAt (fun t => (M t)⁻¹) (-(X * A z)) z := by
    apply (inverse_derivative hM hn).congr_deriv
    simp only [neg_mul,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),mul_one,X]
  let T : Mat r →L[ℂ] Mat r := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := fun _ _ => rfl }
  have ht := T.hasFDerivAt.comp_hasDerivAt z hi
  apply ((ht.mul_const Q).fun_mul hi).congr_deriv
  change (-(X * A z)).transpose * Q * X + X.transpose * Q * -(X * A z) =
    -(A z).transpose * (X.transpose * Q * X) - X.transpose * Q * X * A z
  simp only [transpose_neg,transpose_mul,neg_mul,mul_neg,mul_assoc,sub_eq_add_neg]

end FlatForm
end
end ZilberPink.Fuchsian
