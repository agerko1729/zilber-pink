import ZilberPink.DirichletCollarDepth

/-!
# A smooth cutoff controlled by the distance to the frontier
-/

namespace ZilberPink.Energy.Dirichlet.Collar

open Function Set Filter Metric MeasureTheory Weak
open scoped Topology ContDiff
noncomputable section

variable (D : Set ℂ) {δ : ℝ} (hδ : 0 < δ)

private def raw (δ : ℝ) (z : ℂ) := max 0 (min 1 (depth D z / δ - 2))

private theorem raw_bounds (δ : ℝ) (z : ℂ) : raw D δ z ∈ Icc 0 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem raw_lipschitz : LipschitzWith ⟨δ⁻¹,(inv_pos.mpr hδ).le⟩ (raw D δ) := by
  have h : LipschitzWith ⟨δ⁻¹,(inv_pos.mpr hδ).le⟩ (fun z => depth D z / δ - 2) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    have he := (depth_lipschitz D).dist_le_mul x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at he
    change dist (depth D x / δ - 2) (depth D y / δ - 2) ≤ δ⁻¹ * dist x y
    rw [Real.dist_eq,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos hδ,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left he (inv_pos.mpr hδ).le
  exact (h.const_min 1).const_max 0

private def bump : ContDiffBump (0:ℂ) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩

def cutoff := mollify (bump hδ) (raw D δ)

theorem smooth : ContDiff ℝ ∞ (cutoff D hδ) := smooth_mollify _ (raw_lipschitz D hδ).continuous

theorem bounds (z : ℂ) : cutoff D hδ z ∈ Icc 0 1 := by
  have he : 0 ≤ cutoff D hδ z := integral_nonneg fun x =>
    mul_nonneg ((bump hδ).nonneg_normed x) (raw_bounds D δ (z-x)).1
  have ht : ‖cutoff D hδ z‖ ≤ 1 := norm_mollify_le _ (fun x => by
    rw [Real.norm_of_nonneg (raw_bounds D δ x).1]; exact (raw_bounds D δ x).2) z
  exact ⟨he,le_trans (le_abs_self _) ht⟩

theorem rate (z : ℂ) : ‖fderiv ℝ (cutoff D hδ) z‖ ≤ δ⁻¹ := by
  have h := raw_lipschitz D hδ
  rw [cutoff,fderiv_mollify _ h]
  exact norm_mollify_le _ (fun _ => norm_fderiv_le_of_lipschitz ℝ h) z

private theorem constant {z : ℂ} {a : ℝ} (h : ∀ y ∈ ball z δ, raw D δ y = a) :
    cutoff D hδ z = a := by
  have he := h z (mem_ball_self hδ)
  exact ((bump hδ).normed_convolution_eq_right (fun y hy => (h y hy).trans he.symm)).trans he

theorem outer {z : ℂ} (hz : depth D z < δ) : cutoff D hδ =ᶠ[𝓝 z] 0 := by
  filter_upwards [((depth_lipschitz D).continuous.tendsto z).eventually (eventually_lt_nhds hz)] with w hw
  apply constant D hδ
  intro y hy
  have he : depth D y ≤ depth D w + dist y w := infDist_le_infDist_add_dist
  have ht : depth D y / δ ≤ 2 := (div_le_iff₀ hδ).mpr (by linarith only [he,hw,mem_ball.mp hy])
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))

theorem inner {z : ℂ} (hz : 4 * δ < depth D z) : cutoff D hδ =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [((depth_lipschitz D).continuous.tendsto z).eventually (eventually_gt_nhds hz)] with w hw
  apply constant D hδ
  intro y hy
  have he : depth D w ≤ depth D y + dist w y := infDist_le_infDist_add_dist
  have ht : 3 ≤ depth D y / δ := (le_div_iff₀ hδ).mpr (by linarith only [he,hw,mem_ball'.mp hy])
  rw [raw,min_eq_left (show 1 ≤ depth D y / δ - 2 by linarith only [ht]),max_eq_right zero_le_one]

theorem inside : tsupport (cutoff D hδ) ⊆ interior D := by
  intro z hz
  by_contra! hn
  exact notMem_tsupport_iff_eventuallyEq.mpr (outer D hδ (by rw [depth_zero hn]; exact hδ)) hz

theorem rate_depth (z : ℂ) : ‖fderiv ℝ (cutoff D hδ) z‖ * depth D z ≤ 4 := by
  rcases lt_or_ge (4*δ) (depth D z) with h|h
  · rw [(inner D hδ h).fderiv_eq,fderiv_const_apply,norm_zero,zero_mul]
    norm_num
  calc
    _ ≤ δ⁻¹ * (4 * δ) := mul_le_mul (rate D hδ z) h infDist_nonneg (inv_pos.mpr hδ).le
    _ = 4 := by field_simp

end
end ZilberPink.Energy.Dirichlet.Collar
