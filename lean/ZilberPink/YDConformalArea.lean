import ZilberPink.YDWeight
import ZilberPink.YDCutoffDifferential

/-!
# Conformal area of the support of a test
-/

namespace ZilberPink.Energy.Cutoff

open Set Filter MeasureTheory Function

noncomputable section

def area (B : Set ℂ) (ρ : ℂ → ℝ) : Measure ℂ := (Weak.weighted volume (fun x => (ρ x)^2)).restrict B

variable {B U : Set ℂ} {ρ ψ : ℂ → ℝ}

theorem finite_area (hB : IsCompact B) (hρ : ContinuousOn ρ B) : IsFiniteMeasure (area B ρ) :=
  isFiniteMeasure_restrict.mpr (Weak.weighted_finite hB.isClosed.measurableSet
    ((hρ.pow 2).integrableOn_compact hB) (.of_forall fun _ => sq_nonneg _))

theorem area_integral (hB : MeasurableSet B) (hm : Measurable ρ) (f : ℂ → ℝ) :
    (∫ x, f x ∂area B ρ) = ∫ x in B, f x * (ρ x)^2 :=
  Weak.weighted_integral hB (hm.pow_const 2) (.of_forall fun _ => sq_nonneg _) f

theorem area_total (hB : MeasurableSet B) (hm : Measurable ρ) :
    (area B ρ).real univ = ∫ x in B, (ρ x)^2 := by
  simpa only [integral_const,smul_eq_mul,mul_one,one_mul] using area_integral hB hm (fun _ => 1)

theorem psi_integral (hB : MeasurableSet B) (hm : Measurable ρ) (hp : ∀ x ∈ B, 0 < ρ x) (ψ : ℂ → ℝ) :
    (∫ x, psiGrad ψ ρ x ∂area B ρ) = ∫ x in B, ρ x * ‖fderiv ℝ ψ x‖ := by
  rw [area_integral hB hm]
  refine setIntegral_congr_fun hB fun x hx => ?_
  unfold psiGrad
  have := hp x hx
  field_simp

theorem psi_bounded (hU : IsOpen U) (hB : IsCompact B) (hu : B ⊆ U) (hl : LocallyLipschitzOn U ψ)
    (hc : ContinuousOn ρ B) (hp : ∀ x ∈ B, 0 < ρ x) : ∃ M, ∀ x ∈ B, ‖psiGrad ψ ρ x‖ ≤ M := by
  obtain ⟨C,hC⟩ := hB.exists_bound_of_continuousOn (hc.inv₀ fun x hx => (hp x hx).ne')
  obtain ⟨K,hK⟩ := (Weak.bounds_on_compact hU hl hB hu).1
  refine ⟨(K:ℝ)*C, fun x hx => ?_⟩
  rw [psiGrad,div_eq_mul_inv,norm_mul,norm_norm]
  exact mul_le_mul (hK x hx) (hC x hx) (norm_nonneg _) K.coe_nonneg

theorem measurable_psiGrad (hm : Measurable ρ) (ψ : ℂ → ℝ) : Measurable (psiGrad ψ ρ) :=
  (measurable_fderiv ℝ ψ).norm.div hm

theorem measurable_chiGrad {e : ℂ → ℝ} (he : Measurable e) (A : ℝ) : Measurable (chiGrad A e) :=
  (((smooth_energy A).continuous_deriv (by simp)).measurable.comp he.log).norm

end
end ZilberPink.Energy.Cutoff
