import ZilberPink.ThermalTrials
import ZilberPink.ThermalMean
import ZilberPink.ThermalCoupling

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section
universe u

open MeasureTheory

/-- One cloud probability space and two packet events, common to all
tests and replica sizes at fixed cloud size and outer scale. -/
structure Experiment (t : Scale) where
  Ω : Type u
  measurableSpace : MeasurableSpace Ω
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  A : Packet μ t.delta
  B : Packet μ t.delta

attribute [instance] Experiment.measurableSpace Experiment.prob

namespace Experiment
variable {t : Scale} (E : Experiment t)

abbrev Sample := E.A.event × E.B.event

def law : Measure E.Sample := E.A.law.prod E.B.law

instance : IsProbabilityMeasure E.law := by unfold law; infer_instance

structure Test where
  I : Type
  S : Sectors E.μ I
  bridge : S.Bridge
  vol : E.Ω → ℝ
  measurable : Measurable vol
  limit : ∀ x, Tendsto (fun h => S.normalized h x) atTop (𝓝 (vol x))
  R : ℝ
  pos : 0 < R

/-- From the unscored prices and box rules, the limit and its
measurability do not need to be supplied separately. -/
def test {q d l : ℕ} {T : Matrices.Mat q d l} (P : Matrices.Prices E.μ T)
    (hb : P.MeasuredBoxes) (hh : P.HubBounds) (hm : ∀ h, 0 < h → Measurable (P.sectors.scored h))
    (R : ℝ) (hR : 0 < R) : E.Test where
  I := Matrices.Slice T
  S := P.sectors
  bridge := P.bridge hb
  vol := (P.volume_limit hh).choose
  measurable := by
    let a := fun n : ℕ => (n:ℝ)+1
    have ha : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    apply measurable_of_tendsto_metrizable (f := fun n => P.sectors.normalized (a n))
    · exact fun n => (hm _ (by unfold a;positivity)).sub measurable_const
    exact tendsto_pi_nhds.mpr fun x => ((P.volume_limit hh).choose_spec x).comp ha
  limit := (P.volume_limit hh).choose_spec
  R := R
  pos := hR

namespace Test
variable {E} (F : E.Test)

def error (x : E.Sample) :=
  (|F.vol x.1.val - F.S.spectrum.center| + |F.vol x.2.val - F.S.spectrum.center|) / F.R

theorem nonneg (x : E.Sample) : 0 ≤ F.error x :=
  div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) F.pos.le

theorem difference (x : E.Sample) : |F.vol x.1.val - F.vol x.2.val| / F.R ≤ F.error x := by
  apply div_le_div_of_nonneg_right _ F.pos.le
  simpa only [abs_sub_comm F.S.spectrum.center] using abs_sub_le (F.vol x.1.val) F.S.spectrum.center (F.vol x.2.val)

theorem measurable_error : Measurable F.error := by
  have hu : Measurable (fun z => |F.vol z - F.S.spectrum.center|) := continuous_abs.measurable.comp (F.measurable.sub measurable_const)
  exact ((hu.comp (measurable_subtype_coe.comp measurable_fst)).add
    (hu.comp (measurable_subtype_coe.comp measurable_snd))).div_const _

theorem integrable_error : Integrable F.error E.law := by
  have hi := (F.S.mean_error F.bridge F.limit zero_lt_one).1
  have h₁ := ((E.A.left E.B).integral t.delta_pos hi F.R).1
  have h₂ := ((E.A.right E.B).integral t.delta_pos hi F.R).1
  apply (h₁.add h₂).congr
  exact Eventually.of_forall fun _ => (add_div _ _ _).symm

def pair {C : ℝ} (h : F.S.Fits t C F.R) : Pair E.law F.error t C where
  Ω := E.Ω
  measurableSpace := E.measurableSpace
  μ := E.μ
  prob := E.prob
  I := F.I
  S := F.S
  bridge := F.bridge
  vol := F.vol
  limit := F.limit
  R := F.R
  fits := h
  left := E.A.left E.B
  right := E.A.right E.B
  bound := Eventually.of_forall fun _ => le_rfl

end Test
end Experiment
end
end ZilberPink.Thermal
