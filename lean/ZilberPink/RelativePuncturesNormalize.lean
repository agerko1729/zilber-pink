import ZilberPink.RelativePuncturesRegion
import Mathlib.RingTheory.Polynomial.IntegralNormalization

/-!
# Rescaling the vertical coordinate over the leading-coefficient open
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Coordinates MvPolynomial

noncomputable section

variable {d k : ℕ} {g : Polynomial (Poly (d+k))} {U : Set (Vec d)}

theorem normalize_eval_iff {n : ℕ} {g : Polynomial (Poly n)} (x : Vec n) (z : ℂ) (h : eval x g.leadingCoeff ≠ 0) :
    g.integralNormalization.eval₂ (eval x) (eval x g.leadingCoeff * z) ≠ 0 ↔ g.eval₂ (eval x) z ≠ 0 := by
  by_cases hd : g.natDegree = 0
  · obtain ⟨a,rfl⟩ : ∃ a, g = Polynomial.C a := ⟨_,Polynomial.eq_C_of_natDegree_eq_zero hd⟩
    rw [Polynomial.leadingCoeff_C] at h
    have ha : a ≠ 0 := fun he => h (by rw [he,map_zero])
    simp [Polynomial.integralNormalization_C ha,h]
  rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul (Nat.one_le_iff_ne_zero.mpr hd),
    mul_ne_zero_iff,and_iff_right (pow_ne_zero _ h)]

private theorem normalize_eval (x : Vec (d+k)) (z : ℂ) (h : eval x g.leadingCoeff ≠ 0) :
    g.integralNormalization.eval₂ (eval x) (eval x g.leadingCoeff * z) ≠ 0 ↔ g.eval₂ (eval x) z ≠ 0 :=
  normalize_eval_iff x z h

variable (h : ∀ x ∈ base U k, eval x g.leadingCoeff ≠ 0)

private def expand : C(tube U g,tube U g.integralNormalization) where
  toFun t :=
    let x := Fin.tail t.val
    ⟨Fin.cons (eval x g.leadingCoeff * t.val 0) x,t.property.1,
      (normalize_eval x _ (h x t.property.1)).mpr t.property.2⟩
  continuous_toFun := by
    have ht : Continuous (fun t : tube U g => Fin.tail t.val) := continuous_subtype_val.comp (tubeBase U g).continuous
    have hz : Continuous (fun t : tube U g => t.val 0) := (continuous_apply _).comp continuous_subtype_val
    have he := (g.leadingCoeff.continuous_eval.comp ht).mul hz
    apply Continuous.subtype_mk
    refine continuous_pi fun i => ?_
    cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact he
    · exact (continuous_apply _).comp continuous_subtype_val

include h in
private theorem contracted (t : tube U g.integralNormalization) :
    Fin.cons ((eval (Fin.tail t.val) g.leadingCoeff)⁻¹ * t.val 0) (Fin.tail t.val) ∈ tube U g := by
  have hx := h _ t.property.1
  refine ⟨t.property.1,(normalize_eval _ _ hx).mp ?_⟩
  rw [Fin.cons_zero,← mul_assoc,mul_inv_cancel₀ hx,one_mul]
  exact t.property.2

private def contract : C(tube U g.integralNormalization,tube U g) where
  toFun t := ⟨_,contracted h t⟩
  continuous_toFun := by
    have ht : Continuous (fun t : tube U g.integralNormalization => Fin.tail t.val) :=
      continuous_subtype_val.comp (tubeBase U g.integralNormalization).continuous
    have hz : Continuous (fun t : tube U g.integralNormalization => t.val 0) :=
      (continuous_apply _).comp continuous_subtype_val
    have he := ((g.leadingCoeff.continuous_eval.comp ht).inv₀ (fun t => h _ t.property.1)).mul hz
    apply Continuous.subtype_mk
    refine continuous_pi fun i => ?_
    cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact he
    · exact (continuous_apply _).comp continuous_subtype_val

def normalizeTube : tube U g ≃ₜ tube U g.integralNormalization where
  toFun := expand h
  invFun := contract h
  left_inv t := by
    apply Subtype.ext
    change Fin.cons ((eval (Fin.tail t.val) g.leadingCoeff)⁻¹ * (eval (Fin.tail t.val) g.leadingCoeff * t.val 0))
      (Fin.tail t.val) = t.val
    rw [← mul_assoc,inv_mul_cancel₀ (h _ t.property.1),one_mul,Fin.cons_self_tail]
  right_inv t := by
    apply Subtype.ext
    change Fin.cons (eval (Fin.tail t.val) g.leadingCoeff * ((eval (Fin.tail t.val) g.leadingCoeff)⁻¹ * t.val 0))
      (Fin.tail t.val) = t.val
    rw [← mul_assoc,mul_inv_cancel₀ (h _ t.property.1),one_mul,Fin.cons_self_tail]
  continuous_toFun := (expand h).continuous
  continuous_invFun := (contract h).continuous

end
end ZilberPink.PathCover.PolynomialOpen
