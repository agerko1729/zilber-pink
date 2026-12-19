import ZilberPink.BBTLegendreGroup
import ZilberPink.BBTLegendreSlope
import ZilberPink.LegendreModularOrbits

/-!
# The modular invariant separates classes of polarized frames
-/

namespace ZilberPink.Legendre.Modular

open Coordinates UpperCharts Set Function
open scoped Topology MatrixGroups Matrix.Norms.Elementwise
noncomputable section

theorem slope_modularChange (g : SL(2,ℤ)) {B : Mat 2} (hB : B ∈ Flags) :
    slope ((CM.modularChange g).l * B) = CM.frac g (slope B) := by
  have hn := (upper_column hB).1
  have he (i : Fin 2) : ((CM.modularChange g).l * B) i 0 = CM.row g (slope B) i * B 1 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_two,CM.row,add_mul,mul_assoc,UpperCharts.slope,div_mul_cancel₀ _ hn]
    rfl
  rw [UpperCharts.slope,he,he,mul_div_mul_right _ _ hn]
  rfl

def frameJ (B : Mat 2) := Delta.J (slope B) + 768

theorem analytic_frameJ {B : Mat 2} (hB : B ∈ Flags) : AnalyticAt ℂ frameJ B :=
  ((Delta.modular_J.analytic _ (upper_column hB).2).comp (analytic_slope hB)).add analyticAt_const

theorem frameJ_mul {e : RationalChange 2} (he : e ∈ level) {B : Mat 2} (hB : B ∈ Flags) :
    frameJ (e.l * B) = frameJ B := by
  obtain ⟨g,rfl⟩ := (mem_level_iff e).mp he
  rw [frameJ,frameJ,slope_modularChange g hB,Delta.modular_J.frac g (upper_column hB).2]

theorem mk_eq_iff_frameJ (B C : Flags) :
    PolarizedQuotient.mk level B = PolarizedQuotient.mk level C ↔ frameJ B.val = frameJ C.val := by
  rw [PolarizedQuotient.mk_eq_iff]
  constructor
  · rintro ⟨e,he,h⟩
    have ht := (steps_iff_slope C.property (e.mul_mem_polarizedFrames he.2 B.property)).mp
      (fun p => (h p).trans (columnSpace_mul ..).symm)
    rw [← frameJ_mul he B.property,frameJ,frameJ,ht]
  intro h
  obtain ⟨g,hg⟩ := (Delta.J_eq_iff (upper_column C.property).2 (upper_column B.property).2).mp
    (add_right_cancel h.symm)
  let e := CM.modularChange g
  have he : e ∈ level := modularChange_mem g
  have ht := (steps_iff_slope C.property (e.mul_mem_polarizedFrames he.2 B.property)).mpr
    (hg.symm.trans (slope_modularChange g B.property).symm)
  exact ⟨e,he,fun p => (ht p).trans (columnSpace_mul ..)⟩

def polarizedJ : PolarizedQuotient 1 label form level → ℂ :=
  Quotient.lift (fun C : Flags => frameJ C.val) (fun B C h => (mk_eq_iff_frameJ B C).mp (Quotient.sound h))

theorem continuous_polarizedJ : Continuous polarizedJ := by
  apply continuous_quot_lift
  exact continuous_iff_continuousAt.mpr fun B => (analytic_frameJ B.property).continuousAt.comp
    continuous_subtype_val.continuousAt

theorem injective_polarizedJ : Injective polarizedJ := by
  rintro x y h
  obtain ⟨B,rfl⟩ := Quotient.exists_rep x
  obtain ⟨C,rfl⟩ := Quotient.exists_rep y
  exact (mk_eq_iff_frameJ B C).mpr h

end
end ZilberPink.Legendre.Modular
