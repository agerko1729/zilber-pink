import ZilberPink.DiskMeasureIntegral

/-!
# Symmetry under complex conjugation
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace MeasureConstruction

variable {n : ℕ} {f g : Vec n → ℝ} {d e : ℝ}

open MeasureTheory Filter
open scoped ENNReal

variable (μ : Measure (Vec n))

def symmetric : Measure (Vec n) := (1/2:ℝ≥0∞) • (μ + μ.map star)

theorem map_symmetric : (symmetric μ).map star = symmetric μ := by
  have hs : Measurable (star : Vec n → Vec n) := continuous_star.measurable
  unfold symmetric
  rw [Measure.map_smul,Measure.map_add _ _ hs,Measure.map_map hs hs,
    show (star : Vec n → Vec n) ∘ star = id by funext z; exact star_star _,Measure.map_id,add_comm]

variable [IsProbabilityMeasure μ]

instance : IsProbabilityMeasure (symmetric μ) := by
  constructor
  have hs : Measurable (star : Vec n → Vec n) := continuous_star.measurable
  rw [symmetric,Measure.smul_apply,Measure.add_apply,Measure.map_apply hs MeasurableSet.univ]
  simp only [Set.preimage_univ,measure_univ,smul_eq_mul,one_add_one_eq_two]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

theorem integral_symmetric (hf : Continuous f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    (∫ z, f z ∂(symmetric μ)) = ∫ z, sym f z ∂μ := by
  have hs : Measurable (star : Vec n → Vec n) := continuous_star.measurable
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hi' : Integrable f (μ.map star) := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hj : Integrable (fun z => f (star z)) μ := hi'.comp_measurable hs
  unfold symmetric sym
  rw [integral_smul_measure,integral_add_measure hi hi',integral_map hs.aemeasurable hf.aestronglyMeasurable,
    integral_div,integral_add hi hj]
  simp [smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem norm_conj (p : ZPoly n) (z : Vec n) :
    ‖MvPolynomial.eval (star z) (cast n p)‖ = ‖MvPolynomial.eval z (cast n p)‖ := by
  have he : (starRingEnd ℂ) (MvPolynomial.eval z (cast n p)) = MvPolynomial.eval (star z) (cast n p) := by
    rw [DiskObstruction.cast,MvPolynomial.eval_map,MvPolynomial.eval_map,MvPolynomial.eval₂_comp_left,
      show (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ from Subsingleton.elim _ _]
    rfl
  rw [← he]
  simp

theorem Respects.symmetric {M : ℝ} (h : Respects μ M) : Respects (symmetric μ) M := by
  rintro p hp m hm g hg ⟨C,hC⟩ he
  have h₀ (z : Vec n) : fs (star z) = fs z := by simp [fs,Pi.star_apply]
  have h₁ := h p hp m hm g hg ⟨C,hC⟩ he
  have h₂ := h p hp m hm (fun z => g (star z)) (hg.comp continuous_star) ⟨C,fun z => hC (star z)⟩
    (fun z => by simpa only [norm_conj,h₀] using he (star z))
  have hi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  have hj : Integrable (fun z => g (star z)) μ := Integrable.of_bound (hg.comp continuous_star).aestronglyMeasurable C
    (ae_of_all _ fun z => hC (star z))
  rw [integral_symmetric μ hg hC]
  unfold sym
  rw [integral_div,integral_add hi hj]
  linarith

theorem exists_symmetric {M ρ : ℝ} (hf : ∀ z, f z ∈ Set.Icc 0 1) (hc : Continuous f) (h : Positive (sym f) M ρ) :
    ∃ μ : Measure (Vec n), IsProbabilityMeasure μ ∧ μ.map star = μ ∧ (∫ z, f z ∂μ) = ρ ∧ Respects μ M := by
  have hs : Continuous (sym f) := (hc.add (hc.comp continuous_star)).div_const _
  obtain ⟨ν,hn,he,hr⟩ := exists_measure (sym_mem hf) hs h
  letI := hn
  exact ⟨symmetric ν,inferInstance,map_symmetric ν,
    (integral_symmetric ν hc (C:=1) (fun z => by rw [abs_of_nonneg (hf z).1]; exact (hf z).2)).trans he,hr.symmetric ν⟩

end MeasureConstruction
end
end ZilberPink.Precision.DiskMoments
