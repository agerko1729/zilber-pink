import Mathlib.Analysis.Complex.ExponentialBounds
import ZilberPink.LineApproxConjugates
import ZilberPink.FineSample

/-!
# Degree and height of a chosen algebraic root

Adjoin the root to the Gaussian field. The height
estimate remains valid in every further number field.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Separation

variable {f : Polynomial ℤ} {z : ℂ}

private theorem map_to_complex (E : CoeffField) :
    (f.map (Int.castRingHom E)).map (algebraMap E ℂ) = poly f := by
  rw [Polynomial.map_map,Subsingleton.elim ((algebraMap E ℂ).comp (Int.castRingHom E)) (Int.castRingHom ℂ)]

private theorem field_of_root (hf : f ≠ 0) (hz : (poly f).eval z = 0) :
    ∃ (J : CoeffField) (_ : NumberField J), Gaussian.field ≤ J ∧ z ∈ J ∧
      Module.finrank ℚ J ≤ Module.finrank ℚ Gaussian.field * f.natDegree := by
  let E := Gaussian.field
  let s := f.map (Int.castRingHom E)
  have hs : s ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom E).injective_int).mpr hf
  let v := C s.leadingCoeff⁻¹ * s
  have hv : v.Monic := by
    change (C s.leadingCoeff⁻¹ * s).leadingCoeff = 1
    rw [leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hs)]
  have he : s.eval₂ (algebraMap E ℂ) z = 0 := by rw [← eval_map,map_to_complex]; exact hz
  have hz : v.eval₂ (algebraMap E ℂ) z = 0 := by unfold v; rw [eval₂_mul,he,mul_zero]
  obtain ⟨J,hJ,hi,hz,hr⟩ := Energy.Characters.Equation.field_of_root hv hz
  exact ⟨J,hJ,hi,hz,hr.trans (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_map_le))⟩

private theorem height_of_root (hf : Irreducible f) (hd : f.natDegree ≠ 0) (hz : (poly f).eval z = 0) :
    ∃ h : ℕ, (f.natDegree:ℝ)*(1+h) ≤ 2*size f ∧
      ∀ (E : CoeffField) [NumberField E] (y : E), (y:ℂ) = z → HeightLE y h := by
  have hd' : (0:ℝ) < f.natDegree := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  let H := (poly f).logMahlerMeasure
  have hp : 0 ≤ H := mahler_nonneg hf.ne_zero
  let h := ⌈2*H/f.natDegree⌉₊
  have h₁ : 2*H ≤ (h:ℝ)*f.natDegree := (div_le_iff₀ hd').mp (Nat.le_ceil _)
  have h₂ : ((h:ℝ)-1)*f.natDegree ≤ 2*H := (le_div_iff₀ hd').mp
    (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*H/f.natDegree by positivity)])
  refine ⟨h,by change (f.natDegree:ℝ)*(1+h) ≤ 2*(f.natDegree+H); linarith,?_⟩
  intro E hE y hy
  have he : (f.map (Int.castRingHom E)).eval y = 0 := by
    apply (algebraMap E ℂ).injective
    rw [map_zero,← eval₂_at_apply,← eval_map,map_to_complex]
    change (poly f).eval (y:ℂ) = 0
    rwa [hy]
  have hb : f.natDegree * absoluteHeight y ≤ H := absoluteHeight_le_mahler hf hd he
  have ha : absoluteHeight y ≤ (h:ℝ)/2 := by nlinarith only [hb,h₁,hd']
  have he := (div_le_iff₀ (show (0:ℝ) < Module.finrank ℚ E by exact_mod_cast Module.finrank_pos)).mp ha
  have hh := mul_nonneg (show (0:ℝ) ≤ h*Module.finrank ℚ E by positivity)
    (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])
  exact he.trans (by nlinarith only [hh])

theorem arithmeticCost_root {m : ℕ} (hf : Irreducible f) (hd : f.natDegree ≠ 0) (hz : (poly f).eval z = 0) :
    ∃ d h : ℕ, Locus.ArithmeticCost (fun _ : Fin m => z) d h ∧
      (d:ℝ)*(1+h) ≤ 2*Module.finrank ℚ Gaussian.field*size f := by
  obtain ⟨h,hc,hh⟩ := height_of_root hf hd hz
  obtain ⟨J,hJ,hg,hy,he⟩ := field_of_root hf.ne_zero hz
  refine ⟨_,h,⟨J,hJ,hg,fun _ => hy,he,fun E hE _ v hv i => hh E (v i) (congrFun hv i)⟩,?_⟩
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ Gaussian.field))]

end
end ZilberPink.Precision.LineApprox
