import Mathlib.Analysis.Complex.ExponentialBounds
import ZilberPink.IsogenyHeightCost

/-!
# Passing between arithmetic cost and ordinary number field heights

For a single parameter the budget is linear in the field
degree times one plus the absolute logarithmic height.
The reverse comparison allows the compositum of two fields.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Precision Separation LineApprox

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

private theorem height_of_cost (e : K →+* E) (x : K) {b : ℕ} (h : 2*parameterCost x ≤ (b:ℝ)) : HeightLE (e x) b := by
  have hk : 1 ≤ (Module.finrank ℚ K:ℝ) := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
  have he : 0 < (Module.finrank ℚ E:ℝ) := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E))
  have hh : absoluteHeight (e x) ≤ (b:ℝ)/2 := by
    rw [absoluteHeight_map,absoluteHeight]
    refine (div_le_self (Height.zero_le_logHeight₁ x) hk).trans ?_
    unfold parameterCost at h
    linarith only [h,hk]
  have ht := (div_le_iff₀ he).mp hh
  exact ht.trans (by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
      rw [mul_assoc ((b:ℝ)*Module.finrank ℚ E)]
      exact le_mul_of_one_le_right (by positivity) (by linarith [Real.log_two_gt_d9])))

theorem cost_of_field (σ : K →+* ℂ) (x : K) {b : ℕ}
    (hb : (2+(Module.finrank ℚ Gaussian.field:ℝ))*parameterCost x ≤ b) : Cost (σ x) b := by
  let J := σ.toRatAlgHom.fieldRange
  let e : K ≃ₐ[ℚ] J := AlgEquiv.ofInjective σ.toRatAlgHom σ.injective
  have : FiniteDimensional ℚ J := e.toLinearEquiv.finiteDimensional
  have : NumberField J := NumberField.of_module_finite ℚ J
  let A := Gaussian.field ⊔ J
  have : NumberField A := NumberField.of_module_finite ℚ A
  have hK : (Module.finrank ℚ K:ℝ) ≤ parameterCost x := le_add_of_nonneg_right (Height.zero_le_logHeight₁ _)
  have hd : Module.finrank ℚ Gaussian.field * Module.finrank ℚ K ≤ b := by
    exact_mod_cast (mul_le_mul (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)) hK
      (Nat.cast_nonneg _) (by positivity)).trans hb
  have hh : 2*parameterCost x ≤ (b:ℝ) := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (zero_le_one.trans (one_le_parameterCost x))).trans hb
  refine ⟨A,inferInstance,le_sup_left,fun _ => (show J ≤ A from le_sup_right) (e x).property,
    (IntermediateField.finrank_sup_le _ _).trans ?_,?_⟩
  · rw [← e.toLinearEquiv.finrank_eq]
    exact hd
  intro F hF hf v hv i
  letI := hF
  let t := (IntermediateField.inclusion (show J ≤ F from le_sup_right.trans hf)).toRingHom.comp e.toRingEquiv.toRingHom
  rw [show v i = t x from Subtype.ext (congrFun hv i)]
  exact height_of_cost t x hh

theorem Cost.compositum {b : ℕ} (hb : 2 ≤ b) {x y : ℂ} (hx : Cost x b) (hy : Cost y b) :
    ∃ (A : CoeffField) (_ : NumberField A) (s t : A), (s:ℂ) = x ∧ (t:ℂ) = y ∧
      parameterCost s + parameterCost t ≤ (b:ℝ)^6 := by
  obtain ⟨E,hE,_,hs,hd,hh⟩ := hx
  obtain ⟨F,hF,_,ht,hf,hk⟩ := hy
  letI := hE
  letI := hF
  let A := E ⊔ F
  have : NumberField A := NumberField.of_module_finite ℚ A
  let s : A := ⟨x,(show E ≤ A from le_sup_left) (hs 0)⟩
  let t : A := ⟨y,(show F ≤ A from le_sup_right) (ht 0)⟩
  have hA : Module.finrank ℚ A ≤ b^2 := by
    rw [pow_two]
    exact (IntermediateField.finrank_sup_le E F).trans (Nat.mul_le_mul hd hf)
  have hB : b ≤ b^2 := Nat.le_self_pow (by decide) _
  have hc := parameterCost_le hA ((hh A le_sup_left (fun _ => s) rfl 0).mono hB)
  have he := parameterCost_le hA ((hk A le_sup_right (fun _ => t) rfl 0).mono hB)
  have h₂ : 4 ≤ (b:ℝ)^2 := by exact_mod_cast (Nat.pow_le_pow_left hb 2)
  refine ⟨A,inferInstance,s,t,rfl,rfl,(add_le_add hc he).trans ?_⟩
  rw [Nat.cast_pow,show (b:ℝ)^6 = (b:ℝ)^2*((b:ℝ)^2)^2 by ring]
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ((b:ℝ)^2))]

end
end ZilberPink.Legendre.IsogenyHeight
