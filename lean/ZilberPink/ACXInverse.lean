import ZilberPink.ACXGauge

/-!
# Horizontal products and inverses in local frames
-/

namespace ZilberPink.Fuchsian

open Filter Coordinates
open scoped Topology Matrix.Norms.Frobenius

variable {r : ℕ} {z : ℂ} {A B : Mat r} {C D F : ℂ → Mat r}

theorem inverse_derivative {D : Mat r} (h : HasDerivAt F D z) (hf : (F z).det ≠ 0) :
    HasDerivAt (fun t => (F t)⁻¹) (-(F z)⁻¹ * D * (F z)⁻¹) z := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hf)
  let T := hu.unit
  have he : (↑T⁻¹ : Mat r) = (F z)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    exact T.val_inv
  have hh := (hasFDerivAt_ringInverse (𝕜 := ℂ) T).comp_hasDerivAt_of_eq z h rfl
  change HasDerivAt (fun t => Ring.inverse (F t)) (-((↑T⁻¹ : Mat r) * D * (↑T⁻¹ : Mat r))) z at hh
  simpa only [he,neg_mul,Matrix.nonsing_inv_eq_ringInverse] using hh

theorem horizontal_of_frames (R : Mat r) (hC : HasDerivAt C (A * C z) z) (hD : HasDerivAt D (B * D z) z)
    (hc : (C z).det ≠ 0) (h : F =ᶠ[𝓝 z] fun y => D y * R * (C y)⁻¹) :
    HasDerivAt F (B * F z - F z * A) z := by
  have hd := (hD.mul_const R).fun_mul (inverse_derivative hC hc)
  have hi := (C z).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hc)
  have he : (B * D z * R) * (C z)⁻¹ + D z * R * (-(C z)⁻¹ * (A * C z) * (C z)⁻¹) =
      B * F z - F z * A := by
    rw [h.self_of_nhds]
    simp only [neg_mul,mul_neg,mul_assoc,hi,mul_one,sub_eq_add_neg]
  exact (hd.congr_deriv he).congr_of_eventuallyEq h

variable {P : Finset ℂ} {U V : ℂ → Mat r}

theorem Horizontal.inverse (h : Horizontal P U V F) (hd : ∀ z ∉ P, (F z).det ≠ 0) :
    Horizontal P V U (fun z => (F z)⁻¹) := by
  intro z hz
  have ha := isUnit_iff_ne_zero.mpr (hd z hz)
  have hh := inverse_derivative (h z hz) (hd z hz)
  apply hh.congr_deriv
  simp only [mul_sub,sub_mul,neg_mul,mul_assoc,(F z).mul_nonsing_inv ha,mul_one,
    (F z).nonsing_inv_mul_cancel_left _ ha,neg_sub_neg]

end ZilberPink.Fuchsian
