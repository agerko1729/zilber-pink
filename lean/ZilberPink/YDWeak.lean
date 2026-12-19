import ZilberPink.YDRegularization
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Weak divergence tested against Lipschitz functions

Only local finiteness and local integrability inside the
open coordinate domain are required. Outside the common
compact support the test and its derivative vanish.
-/

namespace ZilberPink.Energy.Weak

open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff

noncomputable section

structure Divergence (U : Set ℂ) (H : ℂ → ℂ) (μ : Measure ℂ) : Prop where
  finite : ∀ B, IsCompact B → B ⊆ U → μ B ≠ ⊤
  measurable : Measurable H
  integrable : ∀ B, IsCompact B → B ⊆ U → IntegrableOn H B
  parts : ∀ q : ℂ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ U →
    (∫ x, q x ∂μ) = -(∫ x, fderiv ℝ q x (H x))

abbrev Laplacian (U : Set ℂ) (u : ℂ → ℝ) (μ : Measure ℂ) : Prop := Divergence U (gradient u) μ

variable {U B : Set ℂ} {H : ℂ → ℂ} {μ : Measure ℂ} {q : ℂ → ℝ} {K : NNReal}

theorem measurable_gradient (q : ℂ → ℝ) : Measurable (gradient q) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.measurable.comp (measurable_fderiv ℝ q)

theorem measurable_pair (q : ℂ → ℝ) (hm : Measurable H) :
    Measurable (fun x => fderiv ℝ q x (H x)) :=
  (show Continuous (fun p : (ℂ →L[ℝ] ℝ) × ℂ => p.1 p.2) from continuous_fst.clm_apply continuous_snd).measurable.comp
    ((measurable_fderiv ℝ q).prodMk hm)

theorem pair_on (hb : tsupport q ⊆ B) : (∫ x in B, fderiv ℝ q x (H x)) = ∫ x, fderiv ℝ q x (H x) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hb ht)) , ContinuousLinearMap.zero_apply]

theorem test_on (hb : tsupport q ⊆ B) : (∫ x in B, q x ∂μ) = ∫ x, q x ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hb ht))

theorem Divergence.parts_lipschitz (h : Divergence U H μ) (hU : IsOpen U)
    (hq : LipschitzWith K q) (hc : HasCompactSupport q) (hu : tsupport q ⊆ U) :
    (∫ x, q x ∂μ) = -(∫ x, fderiv ℝ q x (H x)) := by
  obtain ⟨B,g,hB,hBU,hqB,hg,hcvg,hK,hd⟩ := exists_regularizations hU hq hc hu
  have he (n : ℕ) : (∫ x in B, g n x ∂μ) = -(∫ x in B, fderiv ℝ (g n) x (H x)) := by
    rw [test_on (hg n).2,pair_on (hg n).2]
    exact h.parts _ (hg n).1 (hB.of_isClosed_subset (isClosed_tsupport _) (hg n).2) ((hg n).2.trans hBU)
  letI : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr (h.finite B hB hBU)
  obtain ⟨M,hM⟩ := hB.exists_bound_of_continuousOn hq.continuous.continuousOn
  have hval : Tendsto (fun n => ∫ x in B, g n x ∂μ) atTop (𝓝 (∫ x in B, q x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M+1)
      (.of_forall fun n => (hg n).1.continuous.aestronglyMeasurable) ?_ (integrable_const _)
      (.of_forall fun x => hcvg.tendsto_at x)
    filter_upwards [Metric.tendstoUniformly_iff.mp hcvg 1 zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem hB.isClosed.measurableSet] with x hx
    have hh := hn x
    rw [dist_comm,dist_eq_norm] at hh
    linarith [norm_sub_norm_le (g n x) (q x),hM x hx]
  have hder : Tendsto (fun n => ∫ x in B, fderiv ℝ (g n) x (H x)) atTop
      (𝓝 (∫ x in B, fderiv ℝ q x (H x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (K:ℝ)*‖H x‖)
      (fun n => (measurable_pair _ h.measurable).aestronglyMeasurable)
      ((h.integrable B hB hBU).norm.const_mul _) ?_ ?_
    · exact fun n => .of_forall fun x =>
        ((fderiv ℝ (g n) x).le_opNorm (H x)).trans (mul_le_mul_of_nonneg_right (hK n x) (norm_nonneg _))
    · filter_upwards [ae_restrict_of_ae hd] with x hx
      exact ((show Continuous (fun f : ℂ →L[ℝ] ℝ => f (H x)) from continuous_id.clm_apply continuous_const).tendsto _).comp hx
  simp_rw [he] at hval
  rw [← test_on hqB,← pair_on hqB]
  exact tendsto_nhds_unique hval hder.neg

end
end ZilberPink.Energy.Weak
