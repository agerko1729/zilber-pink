import ZilberPink.DiskMomentsSupport
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Removing a truncation from an integrable logarithmic inequality
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace MeasureConstruction

variable {n : ℕ} {f g : Vec n → ℝ} {d e : ℝ}

open MeasureTheory Filter
open scoped ENNReal
variable {μ : Measure (Vec n)} [IsProbabilityMeasure μ]

theorem log_of_majorants (hf : Continuous f) {A B : ℝ} (hA : 0 ≤ A)
    (h₁ : ∀ z, f z ≤ Real.exp A)
    (h : ∀ g : Vec n → ℝ, Continuous g → (∃ D, ∀ z, |g z| ≤ D) →
      (∀ z, f z ≤ Real.exp (g z)) → 0 ≤ B + ∫ z, g z ∂μ) :
    (∀ᵐ z ∂μ, 0 < f z) ∧ Integrable (fun z => Real.log (f z)) μ ∧
      0 ≤ B + ∫ z, Real.log (f z) ∂μ := by
  let u (k : ℕ) (z : Vec n) := Real.log (max (Real.exp (-(k:ℝ))) (f z))
  have hp (k : ℕ) (z : Vec n) : 0 < max (Real.exp (-(k:ℝ))) (f z) := (Real.exp_pos _).trans_le (le_max_left _ _)
  have hc k : Continuous (u k) := (continuous_const.max hf).log (fun z => (hp k z).ne')
  have hb (k : ℕ) (z : Vec n) : -(k:ℝ) ≤ u k z ∧ u k z ≤ A := by
    constructor
    · exact (Real.le_log_iff_exp_le (hp k z)).mpr (le_max_left _ _)
    exact (Real.log_le_iff_le_exp (hp k z)).mpr
      (max_le (Real.exp_le_exp.mpr (neg_nonpos.mpr (Nat.cast_nonneg _) |>.trans hA)) (h₁ z))
  have hh (k : ℕ) (z : Vec n) : |u k z| ≤ A+k :=
    abs_le.mpr ⟨by linarith [(hb k z).1],by linarith [(hb k z).2,Nat.cast_nonneg (α:=ℝ) k]⟩
  let v (k : ℕ) (z : Vec n) := ENNReal.ofReal (A-u k z)
  let W (z : Vec n) := ⨆ k, v k z
  have hm k : Measurable (v k) := (measurable_const.sub (hc k).measurable).ennreal_ofReal
  have hmono : Monotone v := by
    intro k l hkl z
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_sub_left
    apply Real.log_le_log (hp l z)
    gcongr
  have hW : ∫⁻ z, W z ∂μ ≤ ENNReal.ofReal (A+B) := by
    unfold W
    rw [lintegral_iSup hm hmono]
    refine iSup_le fun k => ?_
    have hi : Integrable (u k) μ := Integrable.of_bound (hc k).aestronglyMeasurable _ (ae_of_all μ (hh k))
    have ht := h (u k) (hc k) ⟨_,hh k⟩ (fun z => by unfold u; rw [Real.exp_log (hp k z)]; exact le_max_right _ _)
    have hj : Integrable (fun z => A-u k z) μ := (integrable_const A).sub hi
    unfold v
    rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all μ (fun z => sub_nonneg.mpr (hb k z).2)),
      integral_sub (integrable_const A) hi,integral_const,probReal_univ,one_smul]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hf' : ∀ᵐ z ∂μ, 0 < f z := by
    filter_upwards [ae_lt_top (Measurable.iSup hm) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW)] with z hz
    by_contra! hn
    obtain ⟨k,hk⟩ := exists_nat_gt (W z).toReal
    have ht : ENNReal.ofReal (A - u k z) ≤ W z := le_iSup (fun k => v k z) k
    have h' := (ENNReal.ofReal_le_iff_le_toReal hz.ne).mp ht
    unfold u at h'
    rw [max_eq_left (hn.trans (Real.exp_nonneg _)),Real.log_exp] at h'
    change _ ≤ (W z).toReal at h'
    linarith
  let L := fun z => A - Real.log (f z)
  have hl : 0 ≤ᵐ[μ] L := hf'.mono (fun z hz => sub_nonneg.mpr ((Real.log_le_iff_le_exp hz).mpr (h₁ z)))
  have hL : ∫⁻ z, ENNReal.ofReal (L z) ∂μ ≤ ENNReal.ofReal (A+B) := by
    apply le_trans _ hW
    refine lintegral_mono_ae (hf'.mono fun z hz => ?_)
    obtain ⟨k,hk⟩ := exists_nat_gt (-Real.log (f z))
    have hz' : Real.exp (-(k:ℝ)) ≤ f z := (Real.le_log_iff_exp_le hz).mp (by linarith)
    have he : ENNReal.ofReal (L z) = v k z := by simp only [L,v,u,max_eq_right hz']
    exact he.le.trans (le_iSup (fun k => v k z) k)
  have hi : Integrable L μ := ⟨(measurable_const.sub hf.measurable.log).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hl).mpr (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  have hi' : Integrable (fun z => Real.log (f z)) μ := by
    convert (integrable_const A).sub hi using 1
    ext z
    simp [L]
  have hAB : 0 ≤ A+B := by
    have := h (fun _ => A) continuous_const ⟨_,fun _ => le_rfl⟩ h₁
    simpa [add_comm] using this
  rw [← ofReal_integral_eq_lintegral_ofReal hi hl,ENNReal.ofReal_le_ofReal_iff hAB] at hL
  unfold L at hL
  rw [integral_sub (integrable_const _) hi',integral_const,probReal_univ,one_smul] at hL
  exact ⟨hf',hi',by linarith⟩

end MeasureConstruction
end
end ZilberPink.Precision.DiskMoments
