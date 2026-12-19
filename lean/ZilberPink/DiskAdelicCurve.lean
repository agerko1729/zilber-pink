import ZilberPink.DiskAdelicFormula
import ZilberPink.DiskHeightTuple

/-!
# The lifted system as a normalized adelic curve

The formulation uses a measure space of absolute values with integrable
logs and the product formula. Normalization uses the height of two.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

open FunctionField MeasureTheory Filter
namespace Adelic
variable {n d : ℕ}
open scoped ENNReal

open Heights

structure Curve (L : Type) [Field L] where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  abs : Ω → AbsoluteValue L ℝ
  measurable : ∀ x, Measurable (fun v => abs v x)
  integrable : ∀ x ≠ 0, Integrable (fun v => Real.log (abs v x)) μ
  product : ∀ x ≠ 0, (∫ v, Real.log (abs v x) ∂μ) = 0
  normalized : (∫ v, Real.log (max 1 (abs v 2)) ∂μ) = Real.log 2

attribute [instance] Curve.space

def Curve.tuple {L : Type} [Field L] (B : Curve L) {ι : Type} (x : ι → L) :=
  ∫ v, Real.log (⨆ j, B.abs v (x j)) ∂B.μ

variable {L : Type} [Field L] [Algebra (K n) L] [FiniteDimensional (K n) L] {P : Distribution n} (S : System P L)

def lifted : Curve L where
  Ω := Space n (Module.finrank (K n) L)
  μ := measure P (Module.finrank (K n) L)
  abs := absolute S
  measurable := measurable_value S
  integrable _ hx := (log_product S hx).1
  product _ hx := (log_product S hx).2
  normalized := log_two S

variable {R : Type} [CommRing R] (φ : R →+* L)

theorem value_measurable (t : Form R) : Measurable (fun v => t.value (fun x => absolute S v (φ x))) := by
  induction t with
  | atom x => exact (measurable_const.max (measurable_value S (φ x))).log
  | join _ _ ha hb => exact ha.max hb
  | tensor _ _ ha hb => exact ha.add hb

theorem tuple_eq (t : Form R) :
    (lifted S).tuple (fun x : t.entries => φ x.val) = height S φ t := by
  let f := fun v => t.value (fun x => absolute S v (φ x))
  have he (v) : Real.log (⨆ x : t.entries, absolute S v (φ x.val)) = f v := by
    rw [t.local_max (fun x => absolute S v (φ x)) (fun _ => (absolute S v).nonneg _) (by simp) (by simp),Real.log_exp]
  have hh (i) : (fun z => f (complexPlace i z)) =ᵐ[P.μ] (fun z => t.value (fun x => ‖S.σ z i (φ x)‖)) := by
    filter_upwards [S.lists] with z hz
    exact congrArg (fun a => t.value a) (funext fun x => at_complex S hz i (φ x))
  have hi (i) : Integrable (f ∘ complexPlace i) P.μ := by
    refine (arch_integrable S φ t).mono' ((value_measurable S φ t).comp (measurable_complexPlace i)).aestronglyMeasurable ?_
    filter_upwards [hh i] with z hz
    rw [Function.comp_apply,hz,Real.norm_eq_abs,abs_of_nonneg (t.nonneg _)]
    exact Finset.single_le_sum (f:=fun j => t.value (fun x => ‖S.σ z j (φ x)‖))
      (fun j _ => t.nonneg _) (Finset.mem_univ i)
  have hf : ∀ᶠ p : ZPoly n in cofinite, ∀ i, f (discretePlace (some p) i) = 0 := by
    filter_upwards [finite_support S φ t] with p hp i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => t.nonneg _)).mp hp i (Finset.mem_univ _)
  have hu : (fun z => ∑ i, f (complexPlace i z)) =ᵐ[P.μ] archPart S φ t := by
    filter_upwards [ae_all_iff.mpr hh] with z hz
    exact Finset.sum_congr rfl (fun i _ => hz i)
  change (∫ v, Real.log (⨆ x : t.entries, absolute S v (φ x.val)) ∂(measure P _)) = _
  simp only [he]
  rw [(of_sheets P (value_measurable S φ t) hi hf).2,integral_congr_ae hu]
  rfl

end Adelic
end FieldCover
end
end ZilberPink.Precision.DiskMoments
