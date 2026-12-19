import ZilberPink.YDSegment
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Almost every segment of a Lipschitz function

Fix the endpoint y and vary the starting point x.
At each time in the first half-segment the affine map in x
is nonsingular. Apply Rademacher and exchange the two
almost-everywhere quantifiers.
-/

namespace ZilberPink.Energy.Disk

open Filter Set MeasureTheory
open scoped Topology NNReal

noncomputable section

variable (D : Disk) {f : ℂ → ℝ} {K : ℝ≥0}

theorem lipschitz_link (x y : ℂ) : LipschitzWith ‖y-x‖₊ (link x y) := by
  refine LipschitzWith.of_dist_le_mul fun t s => ?_
  have he : link x y t - link x y s = (t-s) • (y-x) := by
    unfold link
    module
  simp only [dist_eq_norm,he,norm_smul,coe_nnnorm,mul_comm,le_refl]

theorem ae_link (hf : LipschitzWith K f) (y : ℂ) :
    ∀ᵐ x ∂D.prob, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (1/2)), DifferentiableAt ℝ f (link x y t) := by
  have h : MeasurableSet {p : ℂ × ℝ | DifferentiableAt ℝ f (link p.1 y p.2)} :=
    (measurableSet_of_differentiableAt ℝ f).preimage
      (show Continuous (fun p : ℂ × ℝ => link p.1 y p.2) by unfold link; fun_prop).measurable
  apply (Measure.ae_ae_comm h).mpr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hs : 1-t ≠ 0 := by linarith [ht.2]
  have hp := (quasiMeasurePreserving_add_left volume (t • y)).comp (Measure.quasiMeasurePreserving_smul volume hs)
  have hd : ∀ᵐ x ∂(volume : Measure ℂ), DifferentiableAt ℝ f (link x y t) :=
    hp.ae (hf.ae_differentiableAt (μ := volume))
  exact Measure.ae_smul_measure (ae_restrict_of_ae hd) _

theorem integrable_gradient {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hf : LipschitzWith K f) {p : X → ℂ} (hp : Measurable p) :
    Integrable (fun x => ‖fderiv ℝ f (p x)‖) μ := by
  refine Integrable.of_bound (((measurable_fderiv ℝ f).norm.comp hp).aestronglyMeasurable) K ?_
  exact .of_forall fun x => by rw [norm_norm]; exact norm_fderiv_le_of_lipschitz ℝ hf

theorem ae_gap_le (hf : LipschitzWith K f) {y : ℂ} (hy : y ∈ D.region) :
    ∀ᵐ x ∂D.prob, gap f x y ≤ 2 * D.radius * (∫ t in Icc 0 (1/2), ‖fderiv ℝ f (link x y t)‖) := by
  filter_upwards [D.carried,D.ae_link hf y] with x hx hd
  let F := f ∘ link x y
  have hc : AbsolutelyContinuousOnInterval F 0 (1/2) :=
    (hf.comp (lipschitz_link x y)).lipschitzOnWith.absolutelyContinuousOnInterval
  have he := hc.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at he
  have he' : gap f x y = |∫ t in Icc 0 (1/2), deriv F t| := by
    rw [he]
    simp only [gap, F, Function.comp_apply, show link x y 0 = x by simp [link]]
  have hi : IntegrableOn (fun t => ‖fderiv ℝ f (link x y t)‖) (Icc 0 (1/2)) :=
    integrable_gradient hf (lipschitz_link x y).continuous.measurable
  have hxy : ‖y-x‖ ≤ 2 * D.radius := by
    rw [← dist_eq_norm]
    change dist x D.center ≤ D.radius at hx
    change dist y D.center ≤ D.radius at hy
    linarith [dist_triangle_right y x D.center]
  rw [he', ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hi.const_mul _) ?_)
  filter_upwards [hd] with t ht
  have he : deriv F t = fderiv ℝ f (link x y t) (y-x) :=
    (ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_link x y t)).deriv
  rw [he, ← Real.norm_eq_abs, mul_comm]
  exact ((fderiv ℝ f (link x y t)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))

end
end ZilberPink.Energy.Disk
