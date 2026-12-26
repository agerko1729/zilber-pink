import ZilberPink.ThermalReaders
import Mathlib.MeasureTheory.Measure.Prod

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure Packet (μ : Measure Ω) (δ : ℝ) where
  event : Set Ω
  measurable : MeasurableSet event
  delta_pos : 0 < δ
  mass : δ ≤ μ.real event

namespace Packet
variable {δ : ℝ} (A B : Packet μ δ)

def law : Measure A.event := (μ A.event)⁻¹ • μ.comap Subtype.val

theorem map_val : A.law.map Subtype.val = (μ A.event)⁻¹ • μ.restrict A.event := by
  rw [law,Measure.map_smul,map_comap_subtype_coe A.measurable]

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure A.law := by
  have hn : μ A.event ≠ 0 := fun he => by
    have := A.delta_pos.trans_le A.mass
    simp [Measure.real,he] at this
  constructor
  rw [law,Measure.smul_apply,comap_subtype_coe_apply A.measurable,image_univ,Subtype.range_coe]
  exact ENNReal.inv_mul_cancel hn (measure_ne_top μ _)

variable [IsProbabilityMeasure μ]

def left : Reader μ (A.law.prod B.law) δ where
  event := A.event
  measurable := A.measurable
  mass := A.mass
  read := Subtype.val ∘ Prod.fst
  read_ae := (measurable_subtype_coe.comp measurable_fst).aemeasurable
  law := by rw [← Measure.map_map measurable_subtype_coe measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,A.map_val]

def right : Reader μ (A.law.prod B.law) δ where
  event := B.event
  measurable := B.measurable
  mass := B.mass
  read := Subtype.val ∘ Prod.snd
  read_ae := (measurable_subtype_coe.comp measurable_snd).aemeasurable
  law := by rw [← Measure.map_map measurable_subtype_coe measurable_snd,Measure.map_snd_prod,measure_univ,one_smul,B.map_val]

end Packet
end
end ZilberPink.Thermal
