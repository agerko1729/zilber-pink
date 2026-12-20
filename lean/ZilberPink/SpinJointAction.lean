import ZilberPink.SpinFullSkew
import ZilberPink.SpinLiftChange

/-! The standard ternary representation identifies with the skew Lie algebra. -/

namespace ZilberPink.Fuchsian.SpinSquare.Joint

open Coordinates Matrix Module Function Set
noncomputable section
local notation "ι" => algebraMap ℚ ℂ

def hat : Vec 3 →ₗ[ℂ] Mat 3 where
  toFun v := !![0,-v 2,v 1; v 2,0,-v 0; -v 1,v 0,0]
  map_add' v u := by ext i j;fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' t v := by ext i j;fin_cases i <;> fin_cases j <;> simp

theorem hat_injective : Injective hat := by
  intro u v h
  ext i
  fin_cases i
  · exact congrArg (fun T : Mat 3 => T 2 1) h
  · exact congrArg (fun T : Mat 3 => T 0 2) h
  exact congrArg (fun T : Mat 3 => T 1 0) h

theorem hat_transpose (u : Vec 3) : (hat u).transpose = -hat u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hat]

theorem hat_map (u : Vec 3) (σ : ℂ ≃+* ℂ) : (hat u).map σ = hat (σ ∘ u) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hat]

theorem hat_action (A : Mat 3) (u : Vec 3) :
    hat (A.mulVec u) = A.trace • hat u - A.transpose * hat u - hat u * A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hat,Matrix.mul_apply,Matrix.mulVec,Matrix.vecMul,dotProduct,Matrix.trace,Fin.sum_univ_three] <;> ring

def op (Q : Square 3 ℚ) : Vec 3 →ₗ[ℂ] Mat 3 where
  toFun v := (Q.map ι)⁻¹ * hat v
  map_add' v u := by rw [map_add,mul_add]
  map_smul' t v := by rw [map_smul,mul_smul_comm];rfl

variable {Q : Square 3 ℚ}

theorem form_op (hu : IsUnit (Q.map ι).det) (v : Vec 3) : Q.map ι * op Q v = hat v := by
  change Q.map ι * ((Q.map ι)⁻¹ * hat v) = _
  rw [←mul_assoc,mul_nonsing_inv _ hu,one_mul]

theorem op_injective (hu : IsUnit (Q.map ι).det) : Injective (op Q) := by
  intro u v h
  apply hat_injective
  rw [←form_op hu,←form_op hu,h]

theorem op_map (hu : IsUnit (Q.map ι).det) (v : Vec 3) (σ : ℂ ≃+* ℂ) :
    (op Q v).map σ = op Q (σ ∘ v) := by
  have he := congrArg σ.toRingHom.mapMatrix (form_op hu v)
  rw [map_mul] at he
  change (Q.map ι).map σ * (op Q v).map σ = (hat v).map σ at he
  have hq : (Q.map ι).map σ = Q.map ι := by ext; simp
  rw [hq,hat_map,←form_op hu] at he
  exact ((isUnit_iff_isUnit_det _).mpr hu).mul_left_cancel he

def skew (D : Mat 3) : Submodule ℂ (Mat 3) where
  carrier := {T | T.transpose * D = -(D*T)}
  zero_mem' := by simp
  add_mem' {T U} h k := by
    change (T+U).transpose * D = -(D*(T+U))
    rw [transpose_add,add_mul,mul_add,h,k,neg_add]
  smul_mem' t T h := by
    change (t • T).transpose * D = -(D*(t • T))
    rw [transpose_smul,smul_mul_assoc,mul_smul_comm,h,smul_neg]

theorem op_skew (hu : IsUnit (Q.map ι).det) (hs : (Q.map ι).transpose = Q.map ι) (v : Vec 3) :
    op Q v ∈ skew (Q.map ι) := by
  have ht := congrArg Matrix.transpose (form_op hu v)
  rw [transpose_mul,hs,hat_transpose,←form_op hu] at ht
  exact ht

theorem skew_trace {D T : Mat 3} (hu : IsUnit D.det) (h : T ∈ skew D) : T.trace = 0 := by
  have he : T.transpose * D = -(D*T) := h
  have hh := congrArg (fun A : Mat 3 => (A*D⁻¹).trace) he
  dsimp only at hh
  rw [mul_assoc,mul_nonsing_inv _ hu,mul_one,trace_transpose,neg_mul,trace_neg,trace_mul_comm,
    ←mul_assoc,nonsing_inv_mul _ hu,one_mul] at hh
  linear_combination hh / 2

theorem op_bracket (hu : IsUnit (Q.map ι).det) {T : Mat 3} (h : T ∈ skew (Q.map ι)) (v : Vec 3) :
    op Q (T.mulVec v) = T * op Q v - op Q v * T := by
  have he : T.transpose * Q.map ι = -(Q.map ι*T) := h
  apply ((isUnit_iff_isUnit_det _).mpr hu).mul_left_cancel
  rw [form_op hu,hat_action,skew_trace hu h,zero_smul,zero_sub,←form_op hu,mul_sub,
    ←mul_assoc T.transpose,he,neg_mul,neg_neg,mul_assoc,mul_assoc]

end
end ZilberPink.Fuchsian.SpinSquare.Joint
