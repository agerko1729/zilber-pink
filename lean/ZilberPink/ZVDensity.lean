import ZilberPink.YHFrame
import ZilberPink.YHGradient

/-!
# Dirichlet density under a real planar coordinate change

The sum of the squared tangent norms along the real
and imaginary axes scales by at most the square of
the operator norm of the coordinate differential.
-/

namespace ZilberPink.Energy.Hermitian

open Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {r : ℕ}

private theorem row_apply (f : ℂ →ₗ[ℝ] ℝ) (z : ℂ) : f z = z.re * f 1 + z.im * f Complex.I := by
  have he : z.re • (1:ℂ) + z.im • Complex.I = z := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im z
  conv_lhs => rw [← he,map_add,map_smul,map_smul]
  rfl

private theorem row_le (f : ℂ →ₗ[ℝ] ℝ) (z : ℂ) : (f z)^2 ≤ ‖z‖^2 * ((f 1)^2 + (f Complex.I)^2) := by
  rw [row_apply f z,Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [sq_nonneg (z.re * f Complex.I - z.im * f 1)]

private theorem row_comp (f : ℂ →ₗ[ℝ] ℝ) (L : ℂ →L[ℝ] ℂ) :
    (f (L 1))^2 + (f (L Complex.I))^2 ≤ ‖L‖^2 * ((f 1)^2 + (f Complex.I)^2) := by
  let g := f.comp L.toLinearMap
  let z : ℂ := ⟨g 1,g Complex.I⟩
  have he : (f (L 1))^2 + (f (L Complex.I))^2 = ‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change _ = f (L 1) * f (L 1) + f (L Complex.I) * f (L Complex.I)
    ring
  rw [he]
  by_cases hz : z = 0
  · rw [hz,norm_zero,zero_pow (by decide)]
    positivity
  have hg : f (L z) = ‖z‖^2 := by
    change g z = _
    rw [row_apply g z,Complex.sq_norm,Complex.normSq_apply]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  calc
    _ = (f (L z))^2 := by rw [hg,pow_two (‖z‖^2)]
    _ ≤ ‖L z‖^2 * ((f 1)^2 + (f Complex.I)^2) := row_le f _
    _ ≤ (‖L‖ * ‖z‖)^2 * ((f 1)^2 + (f Complex.I)^2) := by gcongr; exact L.le_opNorm _
    _ = _ := by ring

private theorem complex_comp (f : ℂ →ₗ[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ) :
    ‖f (L 1)‖^2 + ‖f (L Complex.I)‖^2 ≤ ‖L‖^2 * (‖f 1‖^2 + ‖f Complex.I‖^2) := by
  have hr := row_comp (Complex.reLm.comp f) L
  have hi := row_comp (Complex.imLm.comp f) L
  change (f (L 1)).re^2 + (f (L Complex.I)).re^2 ≤ ‖L‖^2 * ((f 1).re^2 + (f Complex.I).re^2) at hr
  change (f (L 1)).im^2 + (f (L Complex.I)).im^2 ≤ ‖L‖^2 * ((f 1).im^2 + (f Complex.I).im^2) at hi
  simp only [Complex.sq_norm,Complex.normSq_apply]
  linarith only [hr,hi]

theorem cartanSq_comp {H : Mat r} (hh : H.PosDef) (f : ℂ →L[ℝ] Mat r) (L : ℂ →L[ℝ] ℂ) :
    cartanSq H (f (L 1)) + cartanSq H (f (L Complex.I)) ≤
      ‖L‖^2 * (cartanSq H (f 1) + cartanSq H (f Complex.I)) := by
  obtain ⟨B,hb,rfl⟩ := exists_gram hh
  simp only [cartanSq_gram hb,frobeniusSq,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  let m : Mat r →ₗ[ℝ] ℂ := {
    toFun := fun x => x p.1 p.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact complex_comp (m.comp ((pull B⁻¹).comp f).toLinearMap) L

theorem density_comp {f : ℂ → ℂ} {H : ℂ → Mat r} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ H (f z)) (hp : (H (f z)).PosDef) :
    density (H ∘ f) z ≤ ‖fderiv ℝ f z‖^2 * density H (f z) := by
  have he (v : ℂ) : cartanSq ((H ∘ f) z) (fderiv ℝ (H ∘ f) z v) =
      cartanSq (H (f z)) (fderiv ℝ H (f z) (fderiv ℝ f z v)) :=
    congrArg _ (DFunLike.congr_fun (hh.hasFDerivAt.comp z hf.hasFDerivAt).fderiv v)
  exact (congrArg₂ (· + ·) (he 1) (he Complex.I)).le.trans
    (cartanSq_comp hp (fderiv ℝ H (f z)) (fderiv ℝ f z))

end ZilberPink.Energy.Hermitian
