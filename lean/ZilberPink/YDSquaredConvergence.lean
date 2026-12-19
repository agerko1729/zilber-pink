import ZilberPink.YDRegularization

/-!
# Square integrable convergence of the regularized tests

Both the functions and their real derivatives converge in
mean square with respect to Euclidean area.
-/

namespace ZilberPink.Energy.Weak

open Filter Metric MeasureTheory Set Function
open scoped Topology ContDiff

noncomputable section

private theorem square_convergence {B : Set ℂ} (hB : IsCompact B) {f : ℕ → ℂ → ℝ}
    (hf : ∀ n, Measurable (f n)) (hs : ∀ n x, x ∉ B → f n x = 0)
    (hh : ∀ n, ∃ M, ∀ x ∈ B, |f n x| ≤ M)
    {C : ℝ} (hb : ∀ᶠ n in atTop, ∀ x ∈ B, |f n x| ≤ C)
    (ht : ∀ᵐ x : ℂ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    (∀ n, Integrable (fun x => f n x ^ 2)) ∧ Tendsto (fun n => ∫ x, f n x ^ 2) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_ne_top
  have hn (n : ℕ) (M : ℝ) (h : ∀ x ∈ B, |f n x| ≤ M) :
      ∀ᵐ x ∂volume.restrict B, ‖f n x ^ 2‖ ≤ M^2 :=
    (ae_restrict_mem hB.isClosed.measurableSet).mono fun x hx => by
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) _
  have hz (n : ℕ) (x : ℂ) (hx : x ∉ B) : f n x ^ 2 = 0 := by rw [hs n x hx,zero_pow two_ne_zero]
  constructor
  · intro n
    obtain ⟨M,hM⟩ := hh n
    apply (integrableOn_iff_integrable_of_support_subset (s := B) ?_).mp
    · exact Integrable.of_bound ((hf n).pow_const 2).aestronglyMeasurable _ (hn n M hM)
    · intro x hx
      by_contra h
      exact hx (hz n x h)
  have hl : Tendsto (fun n => ∫ x in B, f n x ^ 2) atTop (𝓝 (∫ _ in B, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C^2)
      (.of_forall fun n => ((hf n).pow_const 2).aestronglyMeasurable)
      (hb.mono fun n h => hn n C h) (integrable_const _) ?_
    filter_upwards [ae_restrict_of_ae ht] with x hx
    simpa using hx.pow 2
  have he (n : ℕ) : (∫ x in B, f n x ^ 2) = ∫ x, f n x ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz n)
  simpa only [he,integral_zero] using hl

theorem exists_regularizations_square {U : Set ℂ} {q : ℂ → ℝ} {K : NNReal}
    (hU : IsOpen U) (hq : LipschitzWith K q) (hc : HasCompactSupport q) (hu : tsupport q ⊆ U) :
    ∃ (B : Set ℂ) (g : ℕ → ℂ → ℝ),
      IsCompact B ∧ B ⊆ U ∧ tsupport q ⊆ B ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ tsupport (g n) ⊆ B) ∧ TendstoUniformly g q atTop ∧
      (∀ n, Integrable (fun x => (g n x - q x)^2)) ∧
      Tendsto (fun n => ∫ x, (g n x - q x)^2) atTop (𝓝 0) ∧
      (∀ n, Integrable (fun x => ‖fderiv ℝ (g n) x - fderiv ℝ q x‖^2)) ∧
      Tendsto (fun n => ∫ x, ‖fderiv ℝ (g n) x - fderiv ℝ q x‖^2) atTop (𝓝 0) := by
  obtain ⟨B,g,hB,hBU,hqB,hg,ht,hK,hd⟩ := exists_regularizations hU hq hc hu
  have hh := square_convergence hB (f := fun n x => g n x - q x) (C := 1)
    (fun n => ((hg n).1.continuous.sub hq.continuous).measurable)
    (fun n x hx => by dsimp only; rw [image_eq_zero_of_notMem_tsupport (fun hz => hx ((hg n).2 hz)),
      image_eq_zero_of_notMem_tsupport (fun hz => hx (hqB hz)),sub_zero])
    (fun n => hB.exists_bound_of_continuousOn ((hg n).1.continuous.sub hq.continuous).continuousOn)
    ((Metric.tendstoUniformly_iff.mp ht 1 zero_lt_one).mono fun n hn x _ => by
      rw [← Real.dist_eq,dist_comm]; exact (hn x).le)
    (.of_forall fun x => by simpa using (ht.tendsto_at x).sub_const (q x))
  refine ⟨B,g,hB,hBU,hqB,hg,ht,hh.1,hh.2,?_⟩
  have hb (n : ℕ) (x : ℂ) (_ : x ∈ B) : |‖fderiv ℝ (g n) x - fderiv ℝ q x‖| ≤ (K:ℝ)+K := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hK n x) (norm_fderiv_le_of_lipschitz ℝ hq))
  refine square_convergence hB (f := fun n x => ‖fderiv ℝ (g n) x - fderiv ℝ q x‖)
    (fun n => ((measurable_fderiv ℝ (g n)).sub (measurable_fderiv ℝ q)).norm)
    ?_ (fun n => ⟨_,hb n⟩) (.of_forall hb) ?_
  · intro n x hx
    dsimp only
    rw [fderiv_of_notMem_tsupport ℝ (fun hz => hx ((hg n).2 hz)),
      fderiv_of_notMem_tsupport ℝ (fun hz => hx (hqB hz)),sub_zero,norm_zero]
  · filter_upwards [hd] with x hx
    simpa using (hx.sub_const (fderiv ℝ q x)).norm

end
end ZilberPink.Energy.Weak
