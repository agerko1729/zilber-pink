import ZilberPink.YDMollify

/-!
# Compactly supported smooth approximation on an open planar domain

The sequence has common compact support, converges uniformly,
and has uniformly bounded derivatives converging almost everywhere.
-/

namespace ZilberPink.Energy.Weak

open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff

noncomputable section

variable {q : ℂ → ℝ} {K : NNReal} {U : Set ℂ}

theorem exists_regularizations (hU : IsOpen U) (hq : LipschitzWith K q)
    (hc : HasCompactSupport q) (hu : tsupport q ⊆ U) :
    ∃ (B : Set ℂ) (g : ℕ → ℂ → ℝ),
      IsCompact B ∧ B ⊆ U ∧ tsupport q ⊆ B ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ tsupport (g n) ⊆ B) ∧
      TendstoUniformly g q atTop ∧ (∀ n x, ‖fderiv ℝ (g n) x‖ ≤ K) ∧
      (∀ᵐ x : ℂ, Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ q x))) := by
  obtain ⟨r,hr,hsub⟩ := hc.exists_cthickening_subset_open hU hu
  let R := fun n : ℕ => r / ((n:ℝ)+1)
  have hp (n : ℕ) : 0 < R n := by unfold R; positivity
  have hl (n : ℕ) : R n ≤ r := div_le_self hr.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have ht : Tendsto R atTop (𝓝 0) := by
    simpa only [R,div_eq_mul_inv,one_mul,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  let φ : ℕ → ContDiffBump (0:ℂ) := fun n => ⟨R n / 2,R n,half_pos (hp n),half_lt_self (hp n)⟩
  let g := fun n => mollify (φ n) q
  have hg (n : ℕ) (x : ℂ) : fderiv ℝ (g n) x = mollify (φ n) (fderiv ℝ q) x :=
    fderiv_mollify _ hq x
  have hb (x : ℂ) : ‖fderiv ℝ q x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hq
  have hi : LocallyIntegrable (fderiv ℝ q) := by
    refine locallyIntegrable_iff.mpr fun B hB => ?_
    letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_ne_top
    exact Integrable.of_bound (measurable_fderiv ℝ q).aestronglyMeasurable K (.of_forall hb)
  refine ⟨cthickening r (tsupport q),g,hc.cthickening,hsub,self_subset_cthickening _,
    fun n => ⟨smooth_mollify _ hq.continuous,tsupport_mollify _ (hl n)⟩,?_,?_,?_⟩
  · refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
    have hz : Tendsto (fun n => (K:ℝ)*R n) atTop (𝓝 0) := by simpa using ht.const_mul (K:ℝ)
    filter_upwards [hz.eventually (gt_mem_nhds he)] with n hn x
    rw [dist_comm]
    refine lt_of_le_of_lt ?_ hn
    exact (φ n).dist_normed_convolution_le hq.continuous.aestronglyMeasurable fun y hy =>
      (hq.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le K.coe_nonneg)
  · intro n x
    rw [hg]
    exact norm_mollify_le _ hb x
  · simp_rw [hg]
    exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) (K := 2) ht
      (.of_forall fun n => by change R n ≤ 2*(R n / 2); linarith) hi

end
end ZilberPink.Energy.Weak
