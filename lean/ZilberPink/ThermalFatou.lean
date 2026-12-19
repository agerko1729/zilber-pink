import ZilberPink.Energy.Variation

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem mean_of_limit {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {C : ℕ → ℝ} {a : ℝ}
    (hi : ∀ n, Integrable (F n) μ) (hp : ∀ n x, 0 ≤ F n x) (hn : ∀ x, 0 ≤ f x)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (ha : 0 ≤ a)
    (hc : Tendsto C atTop (𝓝 a)) (hb : ∀ n, (∫ x, F n x ∂μ) ≤ C n) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ a := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).1) (Eventually.of_forall hl)
  have he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal a := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop ∂μ := by
        congr 1
        funext x
        exact (ENNReal.tendsto_ofReal (hl x)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) atTop :=
        lintegral_liminf_le' fun n => (hi n).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n => ENNReal.ofReal (C n)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hp n))]
        exact ENNReal.ofReal_le_ofReal (hb n)
      _ = _ := (ENNReal.tendsto_ofReal hc).liminf_eq
  have hf : Integrable f μ := ⟨hm,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr
    (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hn)] at he
  exact ⟨hf,(ENNReal.ofReal_le_ofReal_iff ha).mp he⟩

end
end ZilberPink.Thermal
