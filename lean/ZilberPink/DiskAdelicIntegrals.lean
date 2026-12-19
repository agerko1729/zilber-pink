import ZilberPink.DiskAdelicPlaces

/-!
# Integration on the discrete and complex sheets
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

open FunctionField MeasureTheory Filter
namespace Adelic
variable {n d : ℕ}
open scoped ENNReal

variable (P : Distribution n) {f : Space n d → ℝ}

theorem weight_nonneg (p : ZPoly n) : 0 ≤ P.weight p := by
  rcases eq_or_ne p 0 with rfl|hp
  · have he := P.weight_C 0
    simpa using he.ge
  exact P.weight_nonneg hp

theorem arch_integral (hf : Measurable f) (hi : ∀ i, Integrable (f ∘ complexPlace i) P.μ) :
    Integrable f (archMeasure P d) ∧
    (∫ v, f v ∂(archMeasure P d)) = ∫ z, ∑ i, f (complexPlace i z) ∂P.μ := by
  have h : Integrable f (archMeasure P d) := integrable_sum_measure
    (fun i => (integrable_map_measure hf.aestronglyMeasurable (measurable_complexPlace i).aemeasurable).mpr (hi i))
    ((hasSum_fintype _).summable)
  refine ⟨h,?_⟩
  rw [archMeasure,integral_sum_measure h,tsum_fintype,integral_finsetSum (f:=fun i z => f (complexPlace i z)) _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl (fun i _ => integral_map (measurable_complexPlace i).aemeasurable hf.aestronglyMeasurable)

theorem atoms_integral (hf : Measurable f) (p : Option (ZPoly n)) :
    Integrable f (atoms p d) ∧ (∫ v, f v ∂(atoms p d)) = ∑ i, f (discretePlace p i) := by
  have h : Integrable f (atoms p d) :=
    integrable_sum_measure (fun _ => integrable_dirac' hf.stronglyMeasurable (by simp)) ((hasSum_fintype _).summable)
  refine ⟨h,?_⟩
  rw [atoms,integral_sum_measure h,tsum_fintype]
  exact Finset.sum_congr rfl (fun _ _ => integral_dirac' _ _ hf.stronglyMeasurable)

theorem finite_integral (hf : Measurable f) (hs : ∀ᶠ p : ZPoly n in cofinite, ∀ i, f (discretePlace (some p) i) = 0) :
    Integrable f (finiteMeasure P d) ∧ (∫ v, f v ∂(finiteMeasure P d)) =
      ∑ᶠ p : ZPoly n, P.weight p * ∑ i, f (discretePlace (some p) i) := by
  let m := fun p => ENNReal.ofReal (P.weight p) • atoms (some p) d
  have h (p) : Integrable f (m p) := (atoms_integral hf _).1.smul_measure ENNReal.ofReal_ne_top
  have hh (g : Space n d → ℝ) (hg : Measurable g) (p) :
      (∫ v, g v ∂m p) = P.weight p * ∑ i, g (discretePlace (some p) i) := by
    rw [show m p = _ • atoms (some p) d from rfl,integral_smul_measure,ENNReal.toReal_ofReal (weight_nonneg P p),
      (atoms_integral hg _).2,smul_eq_mul]
  have hv : ∀ᶠ p : ZPoly n in cofinite, (∫ v, ‖f v‖ ∂m p) = 0 := by
    filter_upwards [hs] with p hp
    simp only [hh _ hf.norm p,hp,norm_zero,Finset.sum_const_zero,mul_zero]
  have hw : ∀ᶠ p : ZPoly n in cofinite, (∫ v, f v ∂m p) = 0 := by
    filter_upwards [hs] with p hp
    simp only [hh _ hf p,hp,Finset.sum_const_zero,mul_zero]
  have hi := integrable_sum_measure h (summable_of_hasFiniteSupport hv)
  refine ⟨hi,?_⟩
  change (∫ v, f v ∂Measure.sum m) = _
  rw [integral_sum_measure hi,tsum_eq_finsum hw]
  exact finsum_congr (hh _ hf)

theorem of_sheets (hf : Measurable f) (hi : ∀ i, Integrable (f ∘ complexPlace i) P.μ)
    (hs : ∀ᶠ p : ZPoly n in cofinite, ∀ i, f (discretePlace (some p) i) = 0) :
    Integrable f (measure P d) ∧ (∫ v, f v ∂(measure P d)) =
      ((∫ z, ∑ i, f (complexPlace i z) ∂P.μ) + P.infinity * (∑ i, f (discretePlace none i)) +
        ∑ᶠ p : ZPoly n, P.weight p * ∑ i, f (discretePlace (some p) i)) / d := by
  obtain ⟨ha,ha'⟩ := arch_integral P hf hi
  obtain ⟨hb,hb'⟩ := atoms_integral hf none
  obtain ⟨hc,hc'⟩ := finite_integral P hf hs
  have hd := hb.smul_measure (c:=ENNReal.ofReal P.infinity) ENNReal.ofReal_ne_top
  refine ⟨((ha.add_measure hd).add_measure hc).smul_measure ENNReal.ofReal_ne_top,?_⟩
  rw [measure,integral_smul_measure,integral_add_measure (ha.add_measure hd) hc,integral_add_measure ha hd,
    integral_smul_measure,ha',hb',hc',ENNReal.toReal_ofReal P.nonneg,ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]
  simp only [smul_eq_mul,div_eq_inv_mul]

end Adelic
end FieldCover
end
end ZilberPink.Precision.DiskMoments
