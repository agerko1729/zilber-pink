import ZilberPink.YDPoincare
import ZilberPink.YDSlices

/-!
# The disk estimate for Lipschitz functions

A real Lipschitz function on the closed disk extends to
the plane. Its derivative agrees with the derivative of
the extension off the boundary circle, which has area zero.
-/

namespace ZilberPink.Energy.Disk

open Filter Set MeasureTheory Metric
open scoped Topology NNReal

noncomputable section

variable (D : Disk) {f g : ℂ → ℝ} {K : ℝ≥0}

theorem poincare_lipschitz (hf : LipschitzWith K f) :
    (∫ x, |f x - (∫ y, f y ∂D.prob)| ∂D.prob) ≤
      8 * Real.sqrt (∫ x in D.region, ‖fderiv ℝ f x‖ ^ 2) := by
  let g := fun x => ‖fderiv ℝ f x‖
  haveI : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr D.compact.measure_lt_top.ne
  have hg : IntegrableOn g D.region := integrable_gradient hf measurable_id
  have hg' : Integrable g D.prob := integrable_gradient hf measurable_id
  have hi : Integrable (fun x => g x ^ 2) D.prob := by
    refine Integrable.of_bound ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable (K^2) ?_
    refine .of_forall fun x => ?_
    rw [norm_pow,norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) _
  have he (y : ℂ) (hy : y ∈ D.region) : (∫ x, gap f x y ∂D.prob) ≤ 4 * D.radius * ∫ x, g x ∂D.prob := by
    apply D.integral_gap_of_le hg (fun _ _ => norm_nonneg _) hy _ (D.ae_gap_le hf hy)
    have hc : Continuous (fun p : ℂ × ℝ => link p.1 y p.2) := by unfold link; fun_prop
    exact integrable_gradient hf hc.measurable
  refine (D.mean_of_gap hf.continuous.continuousOn he).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.radius_mul_average_le hg' hi) (by norm_num)

theorem ae_deriv_eq (h : EqOn f g D.region) :
    ∀ᵐ x ∂volume.restrict D.region, fderiv ℝ f x = fderiv ℝ g x := by
  have hm : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ sphere D.center D.radius := by
    simpa only [ae_iff,not_not,setOf_mem_eq] using Measure.addHaar_sphere volume D.center D.radius
  filter_upwards [ae_restrict_mem D.measurable,ae_restrict_of_ae hm] with x hx hn
  have hx' : x ∈ ball D.center D.radius := lt_of_le_of_ne hx hn
  have he : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (isOpen_ball.mem_nhds hx') (fun _ hy =>
    h (ball_subset_closedBall hy))
  exact he.fderiv_eq

/-- The scale-invariant estimate with the real derivative of
the given function, regardless of its values outside the disk. -/
theorem poincare_lipschitzOn (hf : LipschitzOnWith K f D.region) :
    (∫ x, |f x - (∫ y, f y ∂D.prob)| ∂D.prob) ≤
      8 * Real.sqrt (∫ x in D.region, ‖fderiv ℝ f x‖ ^ 2) := by
  obtain ⟨g,hg,he⟩ := hf.extend_real
  have he' : f =ᵐ[D.prob] g := D.carried.mono fun _ hx => he hx
  have hd := D.ae_deriv_eq he
  rw [integral_congr_ae he']
  have hc : (∫ x, |f x - (∫ y, g y ∂D.prob)| ∂D.prob) =
      ∫ x, |g x - (∫ y, g y ∂D.prob)| ∂D.prob := by
    apply integral_congr_ae
    filter_upwards [he'] with x hx
    rw [hx]
  have hh : (∫ x in D.region, ‖fderiv ℝ f x‖ ^ 2) = ∫ x in D.region, ‖fderiv ℝ g x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [hx]
  rw [hc,hh]
  exact D.poincare_lipschitz hg

end
end ZilberPink.Energy.Disk
