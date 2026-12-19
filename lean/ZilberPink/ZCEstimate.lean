import ZilberPink.ZCBound
import ZilberPink.ZCNormalized
import ZilberPink.ZCTotal

/-!
# Pointwise estimate at an end
-/

namespace ZilberPink.Energy.Hermitian.Peripheral

open Set Matrix
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {A : Mat r} (P : Peripheral A)

theorem frobeniusSq_smul (d : ℝ) (T : Mat r) :
    frobeniusSq (d • T) = d ^ 2 * frobeniusSq T := by
  simp only [frobeniusSq, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

theorem axis_bound (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℂ → ℝ) (z u : ℂ) (d : ℝ),
    DifferentiableAt ℝ f z → DifferentiableAt ℝ g z → 1 ≤ f z → g z ∈ Icc 0 1 →
    |d * fderiv ℝ f z u| ≤ K → |d * fderiv ℝ g z u| ≤ K →
    (d * f z) ^ 2 * cartanSq (P.model (f z) (g z)) (fderiv ℝ (fun w => P.model (f w) (g w)) z u) ≤ C := by
  obtain ⟨R, _, hR⟩ := P.normalized_bounds
  obtain ⟨C, hc, hh⟩ := P.term_sum_bound K R
  refine ⟨C, hc, fun f g z u d hf hg hs hv ha hb => ?_⟩
  have hp := zero_lt_one.trans_le hs
  obtain ⟨T, ht, he⟩ := exists_gram (P.pos_model hp hv)
  have hm : pull T⁻¹ (P.model (f z) (g z)) = 1 := by
    rw [he, pull_gram, mul_nonsing_inv _ ht, conjTranspose_one, one_mul]
  have hq := hh (g z) (f z)⁻¹ _ _ (fun k => P.B (f z) k * T⁻¹) hv
    ⟨inv_nonneg.mpr hp.le, inv_le_one_of_one_le₀ hs⟩ ha hb (hR _ _ _ hv hm)
  rw [he, cartanSq_gram ht]
  change (d * f z) ^ 2 * frobeniusSq (pull T⁻¹ _) ≤ C
  rw [← frobeniusSq_smul, P.derivative_scaled T⁻¹ hf hg hp.ne']
  exact hq

theorem density_bound (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℂ → ℝ) (z : ℂ) (d : ℝ),
    DifferentiableAt ℝ f z → DifferentiableAt ℝ g z → 1 ≤ f z → g z ∈ Icc 0 1 → 0 < d →
    ‖fderiv ℝ f z‖ ≤ K / d → ‖fderiv ℝ g z‖ ≤ K / d →
    density (fun w => P.model (f w) (g w)) z ≤ C / (d * f z) ^ 2 := by
  obtain ⟨C, hC, hh⟩ := P.axis_bound K
  refine ⟨2*C, by positivity, fun f g z d hf hg hs hv hd hb hc => ?_⟩
  have h (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ K / d) (u : ℂ) (hu : ‖u‖ = 1) : |d * L u| ≤ K := by
    rw [abs_mul, abs_of_pos hd, mul_comm, ← le_div_iff₀ hd]
    have ht := L.le_opNorm u
    rw [hu, mul_one, Real.norm_eq_abs] at ht
    exact ht.trans hL
  have ht (u : ℂ) (hu : ‖u‖ = 1) := hh f g z u d hf hg hs hv (h _ hb _ hu) (h _ hc _ hu)
  have hp : 0 < f z := zero_lt_one.trans_le hs
  rw [le_div_iff₀ (sq_pos_of_pos (mul_pos hd hp)), mul_comm, density, mul_add, two_mul]
  exact add_le_add (ht _ norm_one) (ht _ Complex.norm_I)

end ZilberPink.Energy.Hermitian.Peripheral
