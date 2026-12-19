import ZilberPink.YDLipschitz

/-!
# A Lipschitz constant from the almost-everywhere derivative

On a closed disk integrate on almost every segment to
any specified point. Continuity gives the bound on every
segment, including its endpoints on the circle.
-/

namespace ZilberPink.Energy.Disk

open Filter Set MeasureTheory Metric
open scoped Topology

variable (D : Disk) {f : ℂ → ℝ} {K L : NNReal}

private theorem ae_link_bound (hf : LipschitzWith L f)
    (h : ∀ᵐ x ∂volume.restrict D.region, ‖fderiv ℝ f x‖ ≤ K)
    (y : ℂ) (hy : y ∈ D.region) :
    ∀ᵐ x ∂volume.restrict D.region, ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1),
      DifferentiableAt ℝ f (link x y t) ∧ ‖fderiv ℝ f (link x y t)‖ ≤ K := by
  have hm : MeasurableSet {p : ℂ × ℝ | DifferentiableAt ℝ f (link p.1 y p.2) ∧ ‖fderiv ℝ f (link p.1 y p.2)‖ ≤ K} :=
    ((measurableSet_of_differentiableAt ℝ f).inter (measurableSet_le (measurable_fderiv ℝ f).norm measurable_const)).preimage
      (show Continuous (fun p : ℂ × ℝ => link p.1 y p.2) by unfold link; fun_prop).measurable
  apply (Measure.ae_ae_comm hm).mpr
  have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hn] with t ht hne
  have hs : 1-t ≠ 0 := sub_ne_zero.mpr hne.symm
  have hp := (quasiMeasurePreserving_add_left volume (t • y)).comp (Measure.quasiMeasurePreserving_smul volume hs)
  have hd := (hf.ae_differentiableAt (μ := volume)).and (ae_imp_of_ae_restrict h)
  filter_upwards [ae_restrict_mem D.measurable,ae_restrict_of_ae (hp.ae hd)] with x hx hb
  exact ⟨hb.1,hb.2 (convex_closedBall _ _ hy hx ht.1 (sub_nonneg.mpr ht.2) (by ring))⟩

private theorem lipschitzOn_of_global (hf : LipschitzWith L f)
    (h : ∀ᵐ x ∂volume.restrict D.region, ‖fderiv ℝ f x‖ ≤ K) : LipschitzOnWith K f D.region := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  let p : ℂ → ℝ := fun z => dist (f z) (f y)
  let q : ℂ → ℝ := fun z => (K:ℝ) * dist z y
  have hc : Continuous p := hf.continuous.dist continuous_const
  have hc' : Continuous q := continuous_const.mul (continuous_id.dist continuous_const)
  have ha : ∀ᵐ z ∂volume.restrict D.region, p z ≤ q z := by
    filter_upwards [D.ae_link_bound hf h y hy] with z hz
    let F := f ∘ link z y
    have hF : AbsolutelyContinuousOnInterval F 0 1 :=
      (hf.comp (lipschitz_link z y)).lipschitzOnWith.absolutelyContinuousOnInterval
    have he := hF.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at he
    have he' : p z = |∫ t in Icc 0 1, deriv F t| := by
      rw [he]
      simp [p,F,link,Real.dist_eq,abs_sub_comm]
    have hb : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 1), |deriv F t| ≤ q z := by
      filter_upwards [hz] with t ht
      have hd : deriv F t = fderiv ℝ f (link z y t) (y-z) :=
        (ht.1.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_link z y t)).deriv
      unfold q
      rw [hd,← Real.norm_eq_abs,dist_comm z,dist_eq_norm]
      exact ((fderiv ℝ f (link z y t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
    rw [he']
    calc
      _ ≤ ∫ t in Icc 0 1, |deriv F t| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Icc (0:ℝ) 1, q z := integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        (integrableOn_const (by simp)) hb
      _ = _ := by simp [Measure.real,Real.volume_Icc]
  have hcl : D.region ⊆ closure (interior D.region) := by
    have ho : ball D.center D.radius ⊆ interior D.region := interior_maximal ball_subset_closedBall isOpen_ball
    exact (closure_ball D.center D.pos.ne').symm.subset.trans (closure_mono ho)
  have ha' : (fun z => min (p z) (q z)) =ᵐ[volume.restrict D.region] p := ha.mono fun _ hz => min_eq_left hz
  exact min_eq_left_iff.mp (Measure.eqOn_of_ae_eq ha' (hc.min hc').continuousOn hc.continuousOn hcl hx)

theorem lipschitzOn_of_ae_bound (hf : LocallyLipschitzOn D.region f)
    (h : ∀ᵐ x ∂volume.restrict D.region, ‖fderiv ℝ f x‖ ≤ K) : LipschitzOnWith K f D.region := by
  obtain ⟨L,hL⟩ := hf.exists_lipschitzOnWith_of_compact D.compact
  obtain ⟨g,hg,he⟩ := hL.extend_real
  have hd : ∀ᵐ x ∂volume.restrict D.region, ‖fderiv ℝ g x‖ ≤ K := by
    filter_upwards [h,D.ae_deriv_eq he] with x h₁ h₂
    rwa [← h₂]
  intro x hx y hy
  rw [he hx,he hy]
  exact D.lipschitzOn_of_global hg hd hx hy

end ZilberPink.Energy.Disk
