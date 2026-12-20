import ZilberPink.SpinFieldFlat
import ZilberPink.FlatFormTransverse

/-!
# A pointwise derivative identity for the highest Hodge column
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3} {C : Realization V A}

open Infinitesimal
variable {F : ℂ → Mat 3} {x : ℂ} (j : Fin 3)

theorem deriv_high (hf : DifferentiableAt ℂ F x) (hd : (F x).det ≠ 0) :
    deriv (highColumn j F) x = -((F x)⁻¹ * deriv F x * (F x)⁻¹).col j := by
  have h := ((FlatForm.col j).hasFDerivAt.comp_hasDerivAt x (inverse_derivative hf.hasDerivAt hd)).deriv
  change deriv (highColumn j F) x = (-(F x)⁻¹ * deriv F x * (F x)⁻¹).col j at h
  rw [h,neg_mul,neg_mul]
  rfl

theorem equation_high (hl : LinearAt A F x) (hd : (F x).det ≠ 0) :
    deriv (highColumn j F) x = -((F x)⁻¹ * A x).col j := by
  have he : deriv F x = A x * F x := hl.deriv
  rw [deriv_high j hl.differentiableAt hd,he,mul_assoc,mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),mul_one]

theorem velocity_high (hf : DifferentiableAt ℂ F x) (hd : (F x).det ≠ 0)
    (G : ℂ → Mat 3) (δ : ArithmeticDerivation) :
    δ x • deriv (highColumn j F) x = δ ∘ highColumn j F x +
      (discrepancy δ F G x).mulVec (highColumn j F x) +
      ((F x)⁻¹ * G x * F x).mulVec (highColumn j F x) := by
  have he : discrepancy δ F G x + (F x)⁻¹ * G x * F x =
      (F x)⁻¹ * (δ.mat (F x) - δ x • deriv F x) := by
    unfold discrepancy
    rw [mul_sub,←mul_assoc,sub_add_cancel]
    rfl
  have hk : δ.mat (F x)⁻¹ +
      ((F x)⁻¹ * (δ.mat (F x) - δ x • deriv F x)) * (F x)⁻¹ =
      -(δ x • ((F x)⁻¹ * deriv F x * (F x)⁻¹)) := by
    rw [δ.mat_inv hd,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]
    abel
  rw [deriv_high j hf hd,add_assoc,←add_mulVec,he,smul_neg]
  exact (congrArg (fun M : Mat 3 => M.col j) hk).symm

theorem scalar_betti (C : Realization V A) (i : Space P) (B G : ℂ → Mat 3) (v : Vec 3)
    (h : B (coord i) = setTrace 0 (G (coord i))) (hb : ∃ c : ℂ, (C.bettiEnd B i).mulVec v = c • v) :
    ∃ c : ℂ, (C.bettiEnd G i).mulVec v = c • v := by
  obtain ⟨c,hc⟩ := hb
  let d := (0 - (G (coord i)).trace) / (3:ℂ)
  have he : C.bettiEnd B i = C.bettiEnd G i + d • 1 := by
    rw [Realization.bettiEnd,Realization.bettiEnd,h,setTrace,mul_add,add_mul,
      mul_smul_comm,mul_one,smul_mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (C.det i))]
    rfl
  refine ⟨c-d,?_⟩
  rw [he,add_mulVec,smul_mulVec,one_mulVec] at hc
  rw [sub_smul,eq_sub_iff_add_eq]
  exact hc

end
end ZilberPink.Fuchsian.SpinSquare.PointField
