import ZilberPink.Energy.Integrals
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Local Dirichlet integrability from a measure inequality

The lower bound on the Laplacian is a distributional input.
On compact sets where the energy lies in a positive bounded band,
it gives integrability of the squared gradient.
-/

namespace ZilberPink.Energy

open Filter MeasureTheory Set

noncomputable section

structure SurfaceEnergy (Ω : Type*) [TopologicalSpace Ω] [MeasurableSpace Ω] where
  mu : Measure Ω
  lap : Measure Ω
  test : Ω → ℝ
  e : Ω → ℝ
  gradSq : Ω → ℝ
  pos : ∀ x, 0 < e x
  measurable : Measurable e
  test_nn : ∀ x, 0 ≤ test x
  test_int : Integrable test lap
  grad_nn : ∀ x, 0 ≤ gradSq x
  grad_meas : Measurable gradSq
  finite : IsFiniteMeasureOnCompacts lap
  lower : mu.withDensity (fun x => ENNReal.ofReal (flux (e x) * gradSq x)) ≤ lap

namespace SurfaceEnergy

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] (S : SurfaceEnergy Ω)

def logEnergy (x : Ω) : ℝ := Real.log (S.e x)

theorem log_meas : Measurable S.logEnergy := S.measurable.log

private theorem density_nn (x : Ω) : 0 ≤ flux (S.e x) * S.gradSq x := by
  have := S.pos x
  have := S.grad_nn x
  unfold flux
  positivity

private theorem density_meas : Measurable (fun x => flux (S.e x) * S.gradSq x) :=
  ((measurable_const.mul S.measurable).div ((measurable_const.add S.measurable).pow_const 3)).mul S.grad_meas

theorem local_flux {K : Set Ω} (hm : MeasurableSet K) (hk : IsCompact K) :
    IntegrableOn (fun x => flux (S.e x) * S.gradSq x) K S.mu ∧
      (∫ x in K, flux (S.e x) * S.gradSq x ∂S.mu) ≤ S.lap.real K := by
  letI := S.finite
  have hl : (∫⁻ x in K, ENNReal.ofReal (flux (S.e x) * S.gradSq x) ∂S.mu) ≤ S.lap K := by
    rw [← withDensity_apply _ hm]
    exact S.lower K
  have hn : ∀ᵐ x ∂S.mu.restrict K, 0 ≤ flux (S.e x) * S.gradSq x := Eventually.of_forall S.density_nn
  have hv : S.lap K < ⊤ := hk.measure_lt_top
  refine ⟨⟨S.density_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr (hl.trans_lt hv)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn S.density_meas.aestronglyMeasurable]
  exact ENNReal.toReal_mono hv.ne hl

theorem local_integrable {K : Set Ω} (hm : MeasurableSet K) (hk : IsCompact K)
    {E : ℝ} (hE : 0 < E) (hb : ∀ x ∈ K, E/2 ≤ S.e x ∧ S.e x ≤ 4*E) :
    IntegrableOn S.gradSq K S.mu := by
  refine ((S.local_flux hm hk).1.div_const (weight E)).mono' S.grad_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [Real.norm_of_nonneg (S.grad_nn x),le_div_iff₀ (weight_pos hE),mul_comm]
  exact mul_le_mul_of_nonneg_right (weight_le_flux hE (hb x hx).1 (hb x hx).2) (S.grad_nn x)

end SurfaceEnergy
end
end ZilberPink.Energy
