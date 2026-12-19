import ZilberPink.ThermalShortfall
import ZilberPink.ThermalFatou
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory
namespace Sectors
variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : Sectors μ I)

/-- Appendix A's absolute mean error at infinite places. The same target
works for every displacement and every packet. -/
theorem mean_error (hb : S.Bridge) {vol : Ω → ℝ}
    (hv : ∀ x, Tendsto (fun h => S.normalized h x) atTop (𝓝 (vol x))) {g : ℝ} (hg : 0 < g) :
    Integrable (fun x => |vol x - S.spectrum.center|) μ ∧
      (∫ x, |vol x - S.spectrum.center| ∂μ) ≤ S.errorBound g := by
  let h := fun n : ℕ => (n : ℝ)+1
  have hh (n : ℕ) : 0 < h n := by unfold h;positivity
  have ht : Tendsto h atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h₁ := S.spectrum.tendsto_center.comp ht
  have h₂ := S.spectrum.tendsto_center.comp (ht.atTop_add (tendsto_const_nhds (x := 2*g)))
  let F := fun n x => |S.normalized (h n) x - S.spectrum.height (h n)|
  have hi (n : ℕ) : Integrable (F n) μ := ((S.int_normalized (hh n)).sub (integrable_const _)).abs
  apply mean_of_limit hi (fun _ _ => abs_nonneg _) (fun _ => abs_nonneg _)
    (fun x => (((hv x).comp ht).sub h₁).abs) (S.errorBound_pos hg) _ (fun n => S.finite_hub_error hb (hh n) hg)
  simpa only [Function.comp_apply,sub_self,mul_zero,add_zero] using
    (((h₁.sub h₂).const_mul 2).const_add (S.errorBound g))

/-- Conditioning the archimedean sample after the global arithmetic average. -/
theorem packet_error (hb : S.Bridge) {vol : Ω → ℝ}
    (hv : ∀ x, Tendsto (fun h => S.normalized h x) atTop (𝓝 (vol x))) {g : ℝ} (hg : 0 < g)
    {A : Set Ω} {δ R : ℝ} (hd : 0 < δ) (hA : δ ≤ μ.real A) (hR : 0 < R) :
    (∫ x in A, |vol x - S.spectrum.center| ∂μ) / (μ.real A * R) ≤ S.errorBound g / (δ * R) := by
  obtain ⟨hi,he⟩ := S.mean_error hb hv hg
  have hs := (setIntegral_le_integral (s := A) hi (Eventually.of_forall fun _ => abs_nonneg _)).trans he
  exact div_le_div₀ (S.errorBound_pos hg) hs (mul_pos hd hR) (mul_le_mul_of_nonneg_right hA hR.le)

end Sectors
end
end ZilberPink.Thermal
