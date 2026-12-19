import ZilberPink.YDLocalTest
import ZilberPink.YDWeak
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrating compact tests against densities
-/

namespace ZilberPink.Energy.Weak

open Set Filter MeasureTheory Function

noncomputable section

variable {U B : Set ℂ} {μ : Measure ℂ} {H : ℂ → ℂ} {q α : ℂ → ℝ}

def weighted (μ : Measure ℂ) (α : ℂ → ℝ) : Measure ℂ := μ.withDensity (fun x => ENNReal.ofReal (α x))

theorem weighted_finite (hB : MeasurableSet B) (hi : IntegrableOn α B μ)
    (hn : ∀ᵐ x ∂μ.restrict B, 0 ≤ α x) : weighted μ α B ≠ ⊤ := by
  rw [weighted,withDensity_apply _ hB,← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.ofReal_ne_top

theorem weighted_integral (hB : MeasurableSet B) (hm : Measurable α)
    (hn : ∀ᵐ x ∂μ.restrict B, 0 ≤ α x) (q : ℂ → ℝ) :
    (∫ x in B, q x ∂weighted μ α) = ∫ x in B, q x * α x ∂μ := by
  rw [weighted,setIntegral_withDensity_eq_setIntegral_toReal_smul hm.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) q hB]
  refine integral_congr_ae (hn.mono fun x hx => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul,mul_comm]

theorem integrable_local (hB : IsCompact B) (hu : B ⊆ U) (hm : μ B ≠ ⊤) (hc : ContinuousOn α U) :
    IntegrableOn α B μ :=
  (hc.mono hu).integrableOn_of_subset_isCompact hB hB.isClosed.measurableSet Subset.rfl hm

theorem integrable_pair (hU : IsOpen U) (hB : IsCompact B) (hu : B ⊆ U) (hm : Measurable H)
    (hi : IntegrableOn H B) (hq : LocallyLipschitzOn U q) :
    IntegrableOn (fun x => fderiv ℝ q x (H x)) B := by
  obtain ⟨K,hK⟩ := (bounds_on_compact hU hq hB hu).1
  refine (hi.norm.const_mul (K:ℝ)).mono' (measurable_pair q hm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hB.isClosed.measurableSet] with x hx
  exact ((fderiv ℝ q x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK x hx) (norm_nonneg _))

theorem integrable_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hB : IsCompact B) (hu : B ⊆ U) (hi : IntegrableOn f B μ) (hc : ContinuousOn α U) :
    IntegrableOn (fun x => α x • f x) B μ := by
  obtain ⟨M,hM⟩ := hB.exists_bound_of_continuousOn (hc.mono hu)
  exact hi.bdd_smul M ((hc.mono hu).aestronglyMeasurable hB.isClosed.measurableSet)
    ((ae_restrict_mem hB.isClosed.measurableSet).mono hM)

theorem Divergence.parts_local (h : Divergence U H μ) (hU : IsOpen U)
    (hq : LocallyLipschitzOn U q) (hc : HasCompactSupport q) (hu : tsupport q ⊆ U) :
    (∫ x, q x ∂μ) = -(∫ x, fderiv ℝ q x (H x)) := by
  obtain ⟨K,hK⟩ := compact_lipschitz hU hq hc hu
  exact h.parts_lipschitz hU hK hc hu

end
end ZilberPink.Energy.Weak
