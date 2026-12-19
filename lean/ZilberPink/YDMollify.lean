import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic

/-!
# Derivatives of a regularized Lipschitz test

Differentiate the test under the integral using Rademacher's
theorem and the common Lipschitz bound. The resulting derivative
is itself a regularization of the almost-everywhere derivative.
-/

namespace ZilberPink.Energy.Weak

open Set Filter Metric MeasureTheory Function ContinuousLinearMap
open scoped Topology ContDiff Convolution

noncomputable section

def mollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ContDiffBump (0 : ℂ)) (q : ℂ → E) : ℂ → E :=
  φ.normed volume ⋆[lsmul ℝ ℝ,volume] q

variable (φ : ContDiffBump (0 : ℂ)) {q : ℂ → ℝ} {K : NNReal}

theorem smooth_mollify (hq : Continuous q) : ContDiff ℝ ∞ (mollify φ q) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hq.locallyIntegrable

theorem fderiv_mollify (hq : LipschitzWith K q) (x : ℂ) :
    fderiv ℝ (mollify φ q) x = mollify φ (fderiv ℝ q) x := by
  let k := φ.normed volume
  let F := fun z y : ℂ => k y * q (z-y)
  let F' := fun y : ℂ => k y • fderiv ℝ q (x-y)
  have hkc : Continuous k := φ.continuous_normed
  have hk (y : ℂ) : 0 ≤ k y := φ.nonneg_normed y
  have hc (z : ℂ) : Continuous (F z) := hkc.mul (hq.continuous.comp (continuous_const.sub continuous_id))
  have hi : Integrable (F x) := (hc x).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right
  have hm : Measurable F' :=
    hkc.measurable.smul ((measurable_fderiv ℝ q).comp (measurable_const.sub measurable_id))
  have hl (y z : ℂ) : ‖F z y - F x y‖ ≤ (k y * K) * ‖z-x‖ := by
    unfold F
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (hk _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using hq.norm_sub_le (z-y) (x-y)) (hk _)
  have hd : ∀ᵐ y : ℂ, HasFDerivAt (fun z => F z y) (F' y) x := by
    have he := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae (hq.ae_differentiableAt (μ := volume))
    filter_upwards [he] with y hy
    have hh := (hy.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).const_mul (k y)
    simpa only [F,F',Function.comp_def,id_eq,comp_id] using hh
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := volume) (F := F) (s := univ)
    univ_mem (fun z _ => (hc z).aestronglyMeasurable) hi hm.aestronglyMeasurable
    (.of_forall fun y z _ => hl y z) (φ.integrable_normed.mul_const (K:ℝ)) hd).2.fderiv

theorem norm_mollify_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) (x : ℂ) : ‖mollify φ f x‖ ≤ M := by
  change ‖∫ y : ℂ, φ.normed volume y • f (x-y)‖ ≤ M
  calc
    _ ≤ ∫ y : ℂ, φ.normed volume y * M := by
      refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const M) (.of_forall fun y => ?_)
      rw [norm_smul,Real.norm_of_nonneg (φ.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (h _) (φ.nonneg_normed y)
    _ = _ := by rw [integral_mul_const,φ.integral_normed,one_mul]

theorem tsupport_mollify {r : ℝ} (hr : φ.rOut ≤ r) :
    tsupport (mollify φ q) ⊆ cthickening r (tsupport q) := by
  refine closure_minimal ?_ isClosed_cthickening
  intro x hx
  by_contra he
  have h (y : ℂ) (hy : y ∈ ball x φ.rOut) : q y = 0 := by
    by_contra hn
    apply he
    apply mem_cthickening_of_dist_le _ y _ _ (subset_closure hn)
    exact (dist_comm x y).le.trans ((mem_ball.mp hy).le.trans hr)
  exact hx ((φ.normed_convolution_eq_right (fun y hy => (h y hy).trans (h x (mem_ball_self φ.rOut_pos)).symm)).trans
    (h x (mem_ball_self φ.rOut_pos)))

end
end ZilberPink.Energy.Weak
