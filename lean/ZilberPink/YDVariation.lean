import ZilberPink.YDSegment

/-!
# Mean variation on a Euclidean disk

Compare two points through their common midpoint.
Fubini's theorem and the affine area estimate bound
the mean variation by the integral of the gradient.
-/

namespace ZilberPink.Energy.Disk

open Filter Set MeasureTheory

noncomputable section

variable (D : Disk) {f g : ℂ → ℝ}

private theorem integrable_half {G : ℂ × ℝ → ℝ}
    (hg : ContinuousOn G (D.region ×ˢ Icc 0 (1/2))) :
    Integrable G (D.prob.prod (volume.restrict (Icc 0 (1/2)))) := by
  rw [prob, Measure.prod_smul_left, Measure.prod_restrict]
  exact (hg.integrableOn_compact (D.compact.prod isCompact_Icc)).smul_measure ENNReal.ofReal_ne_top

private theorem integrable_pairs {G : ℂ × ℂ → ℝ}
    (hg : ContinuousOn G (D.region ×ˢ D.region)) :
    Integrable G (D.prob.prod D.prob) := by
  rw [prob, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict]
  exact ((hg.integrableOn_compact (D.compact.prod D.compact)).smul_measure
    ENNReal.ofReal_ne_top).smul_measure ENNReal.ofReal_ne_top

theorem integral_gap_of_le (hg : IntegrableOn g D.region) (hn : ∀ z ∈ D.region, 0 ≤ g z)
    {y : ℂ} (hy : y ∈ D.region)
    (hgi : Integrable (Function.uncurry (fun x t => g (link x y t)))
      (D.prob.prod (volume.restrict (Icc 0 (1/2)))))
    (he : ∀ᵐ x ∂D.prob, gap f x y ≤ 2*D.radius * ∫ t in Icc 0 (1/2), g (link x y t)) :
    (∫ x, gap f x y ∂D.prob) ≤ 4 * D.radius * ∫ x, g x ∂D.prob := by
  let I := Icc (0 : ℝ) (1/2)
  let G := fun x t => g (link x y t)
  change Integrable (Function.uncurry G) (D.prob.prod (volume.restrict I)) at hgi
  calc
    _ ≤ ∫ x, 2 * D.radius * (∫ t in I, G x t) ∂D.prob :=
      integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hgi.integral_prod_left.const_mul _)
        he
    _ = 2 * D.radius * (∫ t in I, ∫ x, G x t ∂D.prob) := by
      rw [integral_const_mul, integral_integral_swap hgi]
    _ ≤ 2 * D.radius * (∫ _ in I, (4 * ∫ x, g x ∂D.prob)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith [D.pos])
      exact setIntegral_mono_on hgi.integral_prod_right (integrableOn_const (by simp [I]))
        measurableSet_Icc fun _ ht => D.area_link hg hn hy ht
    _ = _ := by
      rw [setIntegral_const]
      simp [I, Measure.real, Real.volume_Icc]
      ring

theorem integral_gap (hf : ∀ z ∈ D.region, DifferentiableAt ℝ f z)
    (hg : ContinuousOn g D.region) (hb : ∀ z ∈ D.region, ‖fderiv ℝ f z‖ ≤ g z)
    {y : ℂ} (hy : y ∈ D.region) :
    (∫ x, gap f x y ∂D.prob) ≤ 4 * D.radius * ∫ x, g x ∂D.prob := by
  let I := Icc (0 : ℝ) (1/2)
  let G := fun x t => g (link x y t)
  have hgc : ContinuousOn (Function.uncurry G) (D.region ×ˢ I) := by
    have hc : Continuous (fun p : ℂ × ℝ => link p.1 y p.2) := by unfold link; fun_prop
    exact hg.comp hc.continuousOn fun _ hp => D.link_mem hp.1 hy hp.2
  have hgi := integrable_half D hgc
  have hn : ∀ z ∈ D.region, 0 ≤ g z := fun z hz => (norm_nonneg _).trans (hb z hz)
  exact D.integral_gap_of_le (hg.integrableOn_compact D.compact) hn hy hgi
    (D.carried.mono fun _ hx => D.gap_le hf hg hb hx hy)

private theorem continuous_gap (hf : ContinuousOn f D.region) :
    ContinuousOn (Function.uncurry (gap f)) (D.region ×ˢ D.region) := by
  have hc : Continuous (fun p : ℂ × ℂ => link p.1 p.2 (1/2)) := by unfold link; fun_prop
  exact ((hf.comp hc.continuousOn (fun _ hp => D.link_mem hp.1 hp.2 (by norm_num))).sub
    (hf.comp continuousOn_fst (fun _ hp => hp.1))).abs

theorem mean_of_gap (hfc : ContinuousOn f D.region)
    (hb : ∀ y ∈ D.region, (∫ x, gap f x y ∂D.prob) ≤ 4 * D.radius * ∫ x, g x ∂D.prob) :
    (∫ x, |f x - (∫ y, f y ∂D.prob)| ∂D.prob) ≤ 8 * D.radius * ∫ x, g x ∂D.prob := by
  have hc := continuous_gap D hfc
  have hi := integrable_pairs D hc
  let A := fun x => ∫ y, gap f x y ∂D.prob
  let B := fun x => ∫ y, gap f y x ∂D.prob
  have hA : Integrable A D.prob := hi.integral_prod_left
  have hB : Integrable B D.prob := hi.integral_prod_right
  have hAB : (∫ x, A x ∂D.prob) = ∫ x, B x ∂D.prob := integral_integral_swap hi
  have hd : ∀ᵐ x ∂D.prob, |f x - (∫ y, f y ∂D.prob)| ≤ A x + B x := by
    filter_upwards [hi.prod_right_ae,hi.prod_left_ae] with x ha hb
    change Integrable (fun y => gap f x y) D.prob at ha
    change Integrable (fun y => gap f y x) D.prob at hb
    rw [abs_sub_comm]
    refine (mean_deviation (D.integrable hfc) _).trans ?_
    unfold A B
    rw [← integral_add ha hb]
    apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (ha.add hb)
    refine .of_forall fun y => ?_
    change |f y - f x| ≤ gap f x y + gap f y x
    unfold gap
    rw [link_mid y x, abs_sub_comm (f y), abs_sub_comm (f (link x y (1/2))) (f x)]
    exact abs_sub_le _ _ _
  have hl := integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hA.add hB) hd
  have hm : (∫ x, B x ∂D.prob) ≤ 4 * D.radius * (∫ x, g x ∂D.prob) := by
    have h := integral_mono_ae hB (integrable_const _) (D.carried.mono fun _ hx =>
      hb _ hx)
    simpa only [integral_const, probReal_univ, one_smul] using h
  change (∫ x, |f x - (∫ y, f y ∂D.prob)| ∂D.prob) ≤ ∫ x, A x + B x ∂D.prob at hl
  rw [integral_add hA hB,hAB] at hl
  linarith

theorem mean_variation (hf : ∀ z ∈ D.region, DifferentiableAt ℝ f z)
    (hg : ContinuousOn g D.region) (hb : ∀ z ∈ D.region, ‖fderiv ℝ f z‖ ≤ g z) :
    (∫ x, |f x - (∫ y, f y ∂D.prob)| ∂D.prob) ≤ 8 * D.radius * ∫ x, g x ∂D.prob := by
  have hfc : ContinuousOn f D.region := fun _ hz => (hf _ hz).continuousAt.continuousWithinAt
  exact D.mean_of_gap hfc fun _ hx => D.integral_gap hf hg hb hx

end
end ZilberPink.Energy.Disk
