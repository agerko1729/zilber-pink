import ZilberPink.ClosedFamilyGaugeProjection
import ZilberPink.Similitude
import ZilberPink.WeilHarmonicConjugation

/-! Uniqueness of a grading from its adjoint action and its first two traces. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

local notation "Qc" => Q.map (algebraMap ℚ ℂ)
local notation "cc" => starRingEnd ℂ

variable {B C D H : Mat r}

theorem derived_trace {G : Set (Mat r)} (hd : ∀ X ∈ lie G, D * X = X * D)
    (h : B ∈ derivedSpan G) : (B * D).trace = 0 := by
  induction h using Submodule.span_induction with
  | mem A h =>
    obtain ⟨X,hX,Y,_,rfl⟩ := h
    rw [sub_mul,trace_sub,mul_assoc,trace_mul_comm X,mul_assoc,hd _ hX,←mul_assoc,sub_self]
  | zero => simp
  | add A B _ _ ha hb => rw [add_mul,trace_add,ha,hb,add_zero]
  | smul c A _ ha => rw [Matrix.smul_mul,trace_smul,ha,smul_zero]

private theorem trace_similar (hB : B.det ≠ 0) (X : Mat r) : (B*X*B⁻¹).trace=X.trace := by
  rw [trace_mul_comm,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hB)]

theorem grade_traces (hB : B.det ≠ 0) (hC : C.det ≠ 0) :
    (grade w a B).trace = (grade w a C).trace ∧
      (grade w a B * grade w a B).trace = (grade w a C * grade w a C).trace := by
  let X := Matrix.diagonal (fun j => ((2 * a j - w : ℤ) : ℂ))
  have he (T : Mat r) (hT : T.det ≠ 0) :
      (grade w a T * grade w a T).trace = (X*X).trace := by
    have h : grade w a T * grade w a T = T*(X*X)*T⁻¹ := by
      simp only [grade,X,mul_assoc,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hT)]
    rw [h,trace_similar hT]
  exact ⟨(trace_similar hB X).trans (trace_similar hC X).symm,(he B hB).trans (he C hC).symm⟩

private theorem skew_of_traceless (h : D.trace=0) (hu : H.det ≠ 0) {c : ℂ}
    (he : D.transpose*H + H*D = c • H) : D.transpose*H + H*D = 0 := by
  by_cases hr : r=0
  · subst r
    ext i
    exact Fin.elim0 i
  have h' := congrArg (fun T : Mat r => (T*H⁻¹).trace) he
  simp only [add_mul,Matrix.smul_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),
    mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hu),trace_add,trace_transpose,
    trace_similar hu,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,h,add_zero] at h'
  have hc : c = 0 := (mul_eq_zero.mp h'.symm).resolve_right (Nat.cast_ne_zero.mpr hr)
  rw [he,hc,zero_smul]

theorem grading_difference_selfadjoint (hB : Polarized w a Q B) (hC : Polarized w a Q C)
    (he : D = grade w a C - grade w a B)
    (hd : D * torusOperator w a B Complex.I = torusOperator w a B Complex.I * D) :
    D.conjTranspose * weilForm w a Q B = weilForm w a Q B * D := by
  obtain ⟨b,hb⟩ := lie_pointGroup_similitude hB (grade_mem_lie w a B hB.basis)
  obtain ⟨c,hc⟩ := lie_pointGroup_similitude hC (grade_mem_lie w a C hC.basis)
  have ht : D.trace=0 := by rw [he,trace_sub,(grade_traces hB.basis hC.basis).1,sub_self]
  have hs : D.transpose * Qc + Qc * D = (c-b) • Qc := by
    rw [he,transpose_sub,sub_mul,mul_sub,sub_smul,←hc,←hb]
    abel
  have hi : D.conjTranspose = -D.transpose := by
    change (WeilHarmonic.conjugateMatrix r D).transpose = _
    rw [he,map_sub,WeilHarmonic.grade_conj hC,WeilHarmonic.grade_conj hB,neg_sub_neg,←neg_sub,transpose_neg]
  have hk := congrArg Matrix.transpose (skew_of_traceless ht (form_invertible hB) hs)
  simp only [transpose_add,transpose_mul,transpose_transpose,transpose_zero] at hk
  rw [hi,weilForm,←mul_assoc,neg_mul,←eq_neg_of_add_eq_zero_left hk,mul_assoc,hd,←mul_assoc]

theorem eq_zero_of_selfadjoint_trace (h : H.PosDef) (hd : D.conjTranspose * H = H * D)
    (ht : (D*D).trace=0) : D=0 := by
  have ha : (H*D).IsHermitian := by rw [IsHermitian,conjTranspose_mul,h.isHermitian.eq,hd]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  have he := Energy.Dirichlet.TraceDistance.norm_tangent h (H*D)
  rw [Energy.Hermitian.cartanSq_hermitian H _ ha,nonsing_inv_mul_cancel_left _ _ hu,pow_two D,ht,Complex.zero_re,mul_zero] at he
  have hh : H*D=0 := by simpa using he
  simpa only [nonsing_inv_mul_cancel_left _ _ hu,mul_zero] using congrArg (H⁻¹ * ·) hh

end
end ZilberPink.Coordinates.ClosedFamily
