import ZilberPink.YDLift
import ZilberPink.YDLipschitz

/-!
# Disk and overlap probabilities on an arbitrary covering

Push forward normalized Euclidean area by the actual disk
sections. The gradient in the bound is the real derivative
of the pulled-back function.
-/

namespace ZilberPink.Energy.DiskLift

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {U : Set ℂ} {π : Ω → U}
  {D E : Disk} (L : DiskLift π D) (M : DiskLift π E)

def prob : Measure Ω := D.prob.map L.lift

def lens : Measure Ω := (D.lens E).prob.map L.lift

instance : IsProbabilityMeasure L.prob := Measure.isProbabilityMeasure_map L.cont.measurable.aemeasurable

instance : IsProbabilityMeasure (L.lens (E := E)) :=
  Measure.isProbabilityMeasure_map L.cont.measurable.aemeasurable

theorem carried [T2Space Ω] : ∀ᵐ y ∂L.prob, y ∈ L.region := by
  apply (ae_map_iff L.cont.measurable.aemeasurable L.compact.isClosed.measurableSet).mpr
  exact D.carried.mono fun z hz => ⟨z,hz,rfl⟩

theorem overlap (hd : D.Next E) (he : EqOn L.lift M.lift (D.region ∩ E.region)) :
    L.lens (E := E) ≤ ENNReal.ofReal 16 • L.prob ∧ L.lens (E := E) ≤ ENNReal.ofReal 16 • M.prob := by
  have h : (D.lens E).prob.map L.lift = (D.lens E).prob.map M.lift :=
    Measure.map_congr ((D.lens E).carried.mono fun _ hz => he (hd.lens_subset hz))
  unfold lens prob
  constructor
  · rw [← Measure.map_smul]
    exact Measure.map_mono hd.lens_le.1 L.cont.measurable
  · rw [h, ← Measure.map_smul]
    exact Measure.map_mono hd.lens_le.2 M.cont.measurable

theorem integral_prob {f : Ω → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂L.prob) = ∫ z, f (L.lift z) ∂D.prob :=
  integral_map L.cont.measurable.aemeasurable hf.aestronglyMeasurable

theorem integrable {f : Ω → ℝ} (hf : Measurable f) (hc : ContinuousOn (f ∘ L.lift) D.region) :
    Integrable f L.prob :=
  (integrable_map_measure hf.aestronglyMeasurable L.cont.measurable.aemeasurable).mpr (D.integrable hc)

theorem poincare {f : Ω → ℝ} (hf : Measurable f) {K : NNReal}
    (hc : LipschitzOnWith K (f ∘ L.lift) D.region) :
    (∫ x, |f x - (∫ y, f y ∂L.prob)| ∂L.prob) ≤
      8 * Real.sqrt (∫ z in D.region, ‖fderiv ℝ (f ∘ L.lift) z‖ ^ 2) := by
  have hm : Measurable (fun x => |f x - (∫ y, f y ∂L.prob)|) :=
    (hf.sub measurable_const).norm
  rw [L.integral_prob hm, L.integral_prob hf]
  exact D.poincare_lipschitzOn hc

end
end ZilberPink.Energy.DiskLift
