import ZilberPink.SpinJetSolution
import ZilberPink.SpinJetInverse

/-!
# Local comparisons between two values of a fundamental matrix
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal
variable {r : ℕ} {δ : ArithmeticDerivation} {x : ℂ} {A B F : ℂ → Mat r} {f : ℂ → ℂ}

def deltaAction (C : ℂ → Mat r) (R : Mat r) (x y : ℂ) := C y * R - R * C x

def bridge (F : ℂ → Mat r) (R : Mat r) (x y : ℂ) := F y * R * (F x)⁻¹

def bridgeSpeed (F : ℂ → Mat r) (R : Mat r) (x y : ℂ) := deriv F y * R * (F x)⁻¹

def bridgeVariation (F B : ℂ → Mat r) (R M : Mat r) (x y : ℂ) :=
  B y * bridge F R x y - bridge F R x y * B x + bridge F M x y

private theorem cancel_transport (D T U : Mat r) (h : IsUnit T.det) :
    T⁻¹ * (D*T+T*U) * T⁻¹ = T⁻¹ * D + U * T⁻¹ := by
  rw [mul_add,add_mul,←mul_assoc T⁻¹ T,nonsing_inv_mul _ h,one_mul,
    mul_assoc T⁻¹ (D*T),mul_assoc D,mul_nonsing_inv _ h,mul_one]

theorem motion_bridge {n : ℕ} {T U : Mat r} {g : ℂ → ℂ} (R : RationalChange r)
    (ht : Motion δ n x F (transportJet F B T)) (hu : Motion δ n (f x) F (transportJet F B U))
    (hd : (F x).det ≠ 0) (h : Drift δ n x f g) :
    Motion δ n x (fun t => bridge F R.l t (f t))
      (fun t => bridgeVariation F B R.l (U*R.l-R.l*T) t (f t) + g t • bridgeSpeed F R.l t (f t)) := by
  have hv := ((hu.comp h).mul (Motion.fixed R)).mul (ht.inv hd)
  refine hv.congr .rfl ?_
  filter_upwards [((continuous_id.matrix_det.continuousAt.comp ht.left.continuousAt).eventually_ne hd)]
    with t hd
  simp only [Function.comp_apply,transportJet,mul_zero,add_zero,bridgeVariation,bridge,bridgeSpeed]
  change (F t).det ≠ 0 at hd
  rw [cancel_transport (B t) (F t) T (isUnit_iff_ne_zero.mpr hd)]
  simp only [add_mul,mul_add,mul_sub,sub_mul,mul_neg,smul_mul_assoc,mul_assoc]
  abel

end
end ZilberPink.Fuchsian.SpinSquare
