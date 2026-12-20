import ZilberPink.ClosedFamilyDeck
import ZilberPink.PolarizedOrbit
import ZilberPink.AAFProjection

/-! Real isometries centralizing the monodromy normalize the
splitting without changing the integral deck action. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

local notation "Qc" => Q.map (algebraMap ℚ ℂ)
local notation "cc" => starRingEnd ℂ

variable {S : Set (Mat r)} {T U B : Mat r}

structure Gauge (S : Set (Mat r)) (Q : Matrix (Fin r) (Fin r) ℚ) (T : Mat r) : Prop where
  basis : T.det ≠ 0
  real : T.map (starRingEnd ℂ) = T
  isometry : T.transpose * Q.map (algebraMap ℚ ℂ) * T = Q.map (algebraMap ℚ ℂ)
  commute : ∀ A ∈ S, A * T = T * A

theorem commute_inv (hT : T.det ≠ 0) (h : U*T=T*U) : U*T⁻¹=T⁻¹*U := by
  have hu := isUnit_iff_ne_zero.mpr hT
  calc
    _ = T⁻¹*(T*U)*T⁻¹ := by rw [nonsing_inv_mul_cancel_left _ _ hu]
    _ = T⁻¹*U := by rw [←h,←mul_assoc,mul_nonsing_inv_cancel_right _ _ hu]

theorem Gauge.one : Gauge S Q 1 := by
  refine ⟨by simp,by simp,by simp,?_⟩
  simp

theorem Gauge.mul (hT : Gauge S Q T) (hU : Gauge S Q U) : Gauge S Q (T*U) := by
  refine ⟨by rw [det_mul]; exact mul_ne_zero hT.basis hU.basis,by rw [Matrix.map_mul,hT.real,hU.real],?_,?_⟩
  · rw [transpose_mul]
    calc
      _ = U.transpose*(T.transpose*Qc*T)*U := by simp only [mul_assoc]
      _ = _ := by rw [hT.isometry,hU.isometry]
  intro A hA
  rw [←mul_assoc,hT.commute A hA,mul_assoc,hU.commute A hA,←mul_assoc]

theorem Gauge.inv (hT : Gauge S Q T) : Gauge S Q T⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr hT.basis
  refine ⟨(isUnit_nonsing_inv_det _ hu).ne_zero,by rw [EndHodge.map_inv cc hT.basis,hT.real],?_,
    fun A hA => commute_inv hT.basis (hT.commute A hA)⟩
  calc
    _ = (T⁻¹).transpose*(T.transpose*Qc*T)*T⁻¹ := by rw [hT.isometry]
    _ = _ := by rw [←mul_assoc,←mul_assoc,←transpose_mul,mul_nonsing_inv _ hu,transpose_one,one_mul,mul_nonsing_inv_cancel_right _ _ hu]

theorem Gauge.polarized (hT : Gauge S Q T) (hB : Polarized w a Q B) : Polarized w a Q (T*B) := by
  refine hB.of_positive_similitude hT.basis hT.real ⟨1,zero_lt_one,fun v u => ?_⟩
  simpa using (pairing_isometry_iff Q Q T).mpr hT.isometry v u

theorem Gauge.weil (hT : Gauge S Q T) (B : Mat r) :
    weilForm w a Q (T⁻¹*B) = T.transpose * weilForm w a Q B * T := by
  have he : T.transpose * (Qc).transpose * T = (Qc).transpose := by
    simpa only [transpose_mul,transpose_transpose,mul_assoc] using congrArg Matrix.transpose hT.isometry
  have hu := isUnit_iff_ne_zero.mpr hT.basis
  have hh : (Qc).transpose * T⁻¹ = T.transpose * (Qc).transpose :=
    (congrArg (· * T⁻¹) he.symm).trans (mul_nonsing_inv_cancel_right _ _ hu)
  simp only [weilForm,torusOperator,Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ hu,←mul_assoc,hh]

theorem Gauge.horizontal {F : ℂ → Mat r} {x : ℂ} (hT : Gauge S Q T) (hf : HorizontalAt w a Q F x) :
    HorizontalAt w a Q (fun z => T*F z) x := by
  obtain ⟨h,F,hF⟩ := hf
  exact ⟨hT.polarized h,_,hF.of_change T hT.basis (.of_forall fun _ _ => (columnSpace_mul ..).symm)⟩

end
end ZilberPink.Coordinates.ClosedFamily
