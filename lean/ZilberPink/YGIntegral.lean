import ZilberPink.YGCount
import ZilberPink.YDConformalArea

/-!
# Bounding integrals over the support by fiber counting

The base integrals are only required on a measurable
set containing the projection of the support.
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set MeasureTheory Filter Function

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {A : PlaneAtlas Ω} {μ : Measure Ω} {B : Set Ω} {ρ : ℂ → ℝ}

theorem EuclideanArea.integral_le (h : A.EuclideanArea μ) (hc : A.FinitelyCovered B) (hm : MeasurableSet B)
    {U : Set ℂ} (hU : MeasurableSet U) (hp : MapsTo A.proj B U)
    {d : ℕ} (hd : ∀ z, (A.fiber B z).ncard ≤ d) {f : ℂ → ℝ}
    (hf : IntegrableOn f U) (hn : ∀ z ∈ U, 0 ≤ f z) :
    IntegrableOn (fun x => f (A.proj x)) B μ ∧ (∫ x in B, f (A.proj x) ∂μ) ≤ d * ∫ z in U, f z := by
  have hl := h.map_le hc hm hU hp hd
  have hi : Integrable f ((d:ENNReal) • volume.restrict U) := hf.smul_measure (by simp)
  have hnn : ∀ᵐ z ∂(d:ENNReal) • volume.restrict U, 0 ≤ f z := by
    rw [← Measure.restrict_smul]
    exact (ae_restrict_mem hU).mono hn
  have hg := hi.mono_measure hl
  refine ⟨hg.comp_measurable A.cont.measurable,?_⟩
  rw [← integral_map A.cont.measurable.aemeasurable hg.aestronglyMeasurable]
  simpa only [integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul] using integral_mono_measure hl hnn hi

def conformal (A : PlaneAtlas Ω) (μ : Measure Ω) (B : Set Ω) (ρ : ℂ → ℝ) : Measure Ω :=
  (μ.withDensity (fun x => ENNReal.ofReal ((ρ (A.proj x))^2))).restrict B

omit [BorelSpace Ω] in
theorem finite_conformal (hm : MeasurableSet B) (hi : IntegrableOn (fun x => (ρ (A.proj x))^2) B μ) :
    IsFiniteMeasure (A.conformal μ B ρ) := by
  apply isFiniteMeasure_restrict.mpr
  rw [withDensity_apply _ hm,← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

theorem integral_conformal (hm : MeasurableSet B) (hρ : Measurable ρ) (f : Ω → ℝ) :
    (∫ x, f x ∂A.conformal μ B ρ) = ∫ x in B, f x * (ρ (A.proj x))^2 ∂μ := by
  have hw : Measurable (fun x => ENNReal.ofReal ((ρ (A.proj x))^2)) :=
    ((hρ.comp A.cont.measurable).pow_const 2).ennreal_ofReal
  rw [conformal,setIntegral_withDensity_eq_setIntegral_toReal_smul hw (.of_forall fun _ => ENNReal.ofReal_lt_top) f hm]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

theorem total_conformal (hm : MeasurableSet B) (hρ : Measurable ρ) :
    (A.conformal μ B ρ).real univ = ∫ x in B, (ρ (A.proj x))^2 ∂μ := by
  simpa only [integral_const,smul_eq_mul,mul_one,one_mul] using
    integral_conformal (A := A) (μ := μ) hm hρ (fun _ => 1)

theorem psi_conformal (hm : MeasurableSet B) (hρ : Measurable ρ) (hp : ∀ x ∈ B, 0 < ρ (A.proj x)) (ψ : ℂ → ℝ) :
    (∫ x, Cutoff.psiGrad ψ ρ (A.proj x) ∂A.conformal μ B ρ) =
      ∫ x in B, ρ (A.proj x) * ‖fderiv ℝ ψ (A.proj x)‖ ∂μ := by
  rw [integral_conformal hm hρ]
  refine setIntegral_congr_fun hm fun x hx => ?_
  unfold Cutoff.psiGrad
  have := hp x hx
  field_simp

end
end ZilberPink.Energy.PlaneAtlas
