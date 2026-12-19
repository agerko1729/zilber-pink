import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Inverting a small perturbation of the plane

The differential bound gives a global homeomorphism and
each point admits a smooth local inverse.
-/

namespace ZilberPink.Energy.Cut

open Function Set

private theorem invertible_differential {L : ℂ →L[ℝ] ℂ} (h : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16) :
    ∃ A : ℂ ≃L[ℝ] ℂ, (A : ℂ →L[ℝ] ℂ) = L := by
  have hi : L.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun z hz => ?_
    have ht := ((L - ContinuousLinearMap.id ℝ ℂ).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg z))
    change L z = 0 at hz
    change ‖L z - z‖ ≤ _ at ht
    rw [hz,zero_sub,norm_neg] at ht
    exact norm_le_zero_iff.mp (by linarith)
  have hs : L.range = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hi))
  exact ⟨ContinuousLinearEquiv.ofBijective L hi hs,ContinuousLinearEquiv.coe_ofBijective ..⟩

theorem exists_diffeomorphism {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (h : ∀ z, ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16) :
    ∃ e : ℂ ≃ₜ ℂ, (e : ℂ → ℂ) = f ∧ ContDiff ℝ 1 (e.symm : ℂ → ℂ) := by
  let id' := ContinuousLinearEquiv.refl ℝ ℂ
  have hd := hf.differentiable one_ne_zero
  have hap : ApproximatesLinearOn f (id' : ℂ →L[ℝ] ℂ) univ (1/16) := by
    apply LipschitzOnWith.approximatesLinearOn
    change LipschitzOnWith _ (f - id) univ
    refine convex_univ.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun z _ => (hd z).sub differentiableAt_id) fun z _ => ?_
    rw [fderiv_sub (hd z) differentiableAt_id,fderiv_id]
    exact NNReal.coe_le_coe.mp (h z)
  have hc : (1/16 : NNReal) < ‖(id'.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change (1/16 : NNReal) < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id,inv_one]
    norm_num
  let e := hap.toHomeomorph (f' := id') f (Or.inr hc)
  have he : (e : ℂ → ℂ) = f := rfl
  choose A hA using fun z => invertible_differential (h z)
  refine ⟨e,he,e.contDiff_symm (f₀' := A) ?_ (he.symm ▸ hf)⟩
  intro z
  rw [he,hA]
  exact (hd z).hasFDerivAt

end ZilberPink.Energy.Cut
