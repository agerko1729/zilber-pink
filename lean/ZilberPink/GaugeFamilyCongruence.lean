import ZilberPink.GaugeFamilySquare

/-!
# Preserving a bilinear form without altering any common isometry
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FormCorrection

open Matrix
variable {r : ℕ} {A B D Q U X Y : Mat r}

def parity (A B : Mat r) :=
  (A.transpose = A ∧ B.transpose = B) ∨ (A.transpose = -A ∧ B.transpose = -B)

theorem commutes (he : U*X = Q) (hU : U.det ≠ 0)
    (ha : A.transpose*U*A = U) (hb : A.transpose*Q*A = Q) : X*A = A*X := by
  have hd : IsUnit (A.transpose*U) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (fun hn => hU (by rw [← ha,det_mul,hn,zero_mul])))
  apply hd.mul_left_cancel
  calc
    _ = A.transpose*(U*X)*A := by simp only [mul_assoc]
    _ = Q := by rw [he,hb]
    _ = (A.transpose*U)*(A*X) := by rw [← mul_assoc,ha,he]

theorem self_adjoint (he : U*X = Q) (h : parity U Q) : X.transpose*U = U*X := by
  have hh := congrArg transpose he
  rw [transpose_mul] at hh
  rw [he]
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · rwa [h,h'] at hh
  rwa [h,h',mul_neg,neg_inj] at hh

theorem inv_at (hQ : Q.det ≠ 0) : ContinuousAt (fun U : Mat r => U⁻¹) Q := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hQ

/-- The correction varies continuously at the desired form and
commutes with every matrix preserving both forms. -/
theorem correction (hQ : Q.det ≠ 0) :
    ∃ T : Mat r → Mat r, ContinuousAt T Q ∧ T Q = 1 ∧ ∀ᶠ U in 𝓝 Q, parity U Q →
      (T U).det ≠ 0 ∧ (T U).transpose*U*T U = Q ∧
      ∀ A, A.transpose*U*A = U → A.transpose*Q*A = Q → T U*A = A*T U := by
  obtain ⟨F,hF,h₁,hf⟩ := square_root r
  let f := fun U : Mat r => U⁻¹*Q
  have he : f Q = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQ)
  have ht : ContinuousAt f Q := (inv_at hQ).mul continuousAt_const
  have hh := ht.tendsto
  rw [he] at hh
  refine ⟨F ∘ f,hF.comp_of_eq ht he,by rw [Function.comp_apply,he,h₁],?_⟩
  filter_upwards [hh.eventually hf,continuous_id.matrix_det.continuousAt.eventually_ne hQ] with U h hU hp
  have hd : U*f U = Q := mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hU)
  have hc : (F (f U)).transpose*U*F (f U) = Q := by rw [h.2.2 U (self_adjoint hd hp),mul_assoc,h.1,hd]
  exact ⟨fun hn => hQ (by rw [← hc,det_mul,show (F (f U)).det = 0 from hn,mul_zero]),
    hc,fun A ha hb => h.2.1 A (commutes hd hU ha hb)⟩

end FormCorrection
end
end ZilberPink.Fuchsian
