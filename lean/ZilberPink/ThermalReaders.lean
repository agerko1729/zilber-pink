import ZilberPink.ThermalVolume
import ZilberPink.ThermalScale

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable {I Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- A projection from the common sample with the indicated conditional law. -/
structure Reader (μ : Measure Ω) (ν : Measure X) (δ : ℝ) where
  event : Set Ω
  measurable : MeasurableSet event
  mass : δ ≤ μ.real event
  read : X → Ω
  read_ae : AEMeasurable read ν
  law : Measure.map read ν = (μ event)⁻¹ • μ.restrict event

variable {μ : Measure Ω} {ν : Measure X}

theorem Reader.integral {δ : ℝ} (r : Reader μ ν δ) (hd : 0 < δ)
    {f : Ω → ℝ} (hf : Integrable f μ) (R : ℝ) :
    Integrable (fun x => f (r.read x) / R) ν ∧
      (∫ x, f (r.read x) / R ∂ν) = (∫ x in r.event, f x ∂μ) / (μ.real r.event * R) := by
  have hn : μ r.event ≠ 0 := by
    intro h
    have := hd.trans_le r.mass
    simp [Measure.real,h] at this
  have hm : Integrable f (Measure.map r.read ν) := by
    rw [r.law]
    exact hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr hn)
  refine ⟨(hm.comp_aemeasurable r.read_ae).div_const R,?_⟩
  rw [integral_div,← integral_map r.read_ae hm.aestronglyMeasurable,
    r.law,integral_smul_measure,ENNReal.toReal_inv]
  simp only [smul_eq_mul,Measure.real,div_eq_mul_inv,mul_inv_rev]
  ring

namespace Sectors
variable [IsProbabilityMeasure μ] (S : Sectors μ I) {t : Scale} {C R : ℝ} {vol : Ω → ℝ}

theorem signal_error (hb : S.Bridge)
    (hv : ∀ x, Tendsto (fun h => S.normalized h x) atTop (𝓝 (vol x)))
    (hf : S.Fits t C R) {A : Set Ω} (hA : t.delta ≤ μ.real A) :
    (∫ x in A, |vol x - S.spectrum.center| ∂μ) / (μ.real A * R) ≤ 6*C^2*t.rate :=
  (S.packet_error hb hv t.g_pos t.delta_pos hA hf.pos).trans hf.estimate

theorem reader_error (hb : S.Bridge)
    (hv : ∀ x, Tendsto (fun h => S.normalized h x) atTop (𝓝 (vol x)))
    (hf : S.Fits t C R) (r : Reader μ ν t.delta) :
    Integrable (fun x => |vol (r.read x) - S.spectrum.center| / R) ν ∧
    (∫ x, |vol (r.read x) - S.spectrum.center| / R ∂ν) ≤ 6*C^2*t.rate := by
  obtain ⟨hi,he⟩ := r.integral t.delta_pos (S.mean_error hb hv t.g_pos).1 R
  exact ⟨hi,he.le.trans (S.signal_error hb hv hf r.mass)⟩

end Sectors
end
end ZilberPink.Thermal
