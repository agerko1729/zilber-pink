import ZilberPink.BoundaryPositivityScale

/-! Holomorphic error terms in the disk coordinate decay faster than all
powers of height, uniformly as the other parameters approach their center. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Filter HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {α : Type*} {l : Filter α} {z : α → ℂ}

def disk (z : ℂ) := Complex.exp (turn*z)

theorem norm_disk (z : ℂ) : ‖disk z‖ = Real.exp (-(2*Real.pi)*z.im) := by
  simp [disk,Complex.norm_exp,turn,Complex.mul_re,Complex.mul_im]

theorem height_infty (h : Tendsto (fun x => disk (z x)) l (𝓝 0)) : Tendsto (fun x => (z x).im) l atTop := by
  refine tendsto_atTop.mpr fun c => ?_
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ (Real.exp_pos (-(2*Real.pi)*c)))] with x hx
  rw [dist_zero_right,norm_disk,Real.exp_lt_exp,neg_mul,neg_mul,neg_lt_neg_iff] at hx
  exact (lt_of_mul_lt_mul_left hx (by positivity)).le

theorem height_decay (hy : Tendsto (fun x => (z x).im) l atTop) (k : ℤ) :
    Tendsto (fun x => ‖(Real.sqrt (z x).im : ℂ)^k‖ * ‖disk (z x)‖) l (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1/2:ℝ)*(k:ℝ)) (2*Real.pi) (by positivity)).comp hy
  refine hh.congr' ?_
  filter_upwards [hy.eventually (eventually_gt_atTop 0)] with x hx
  dsimp only [Function.comp_apply]
  rw [norm_disk,norm_zpow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.rpow_mul hx.le,Real.rpow_intCast,Real.sqrt_eq_rpow]

theorem disk_zero (hy : Tendsto (fun x => (z x).im) l atTop) :
    Tendsto (fun x => disk (z x)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [zpow_zero,norm_one,one_mul] using height_decay hy 0

theorem analytic_rapid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    {y₀ : E} {y : α → E} {F : ℂ × E → Mat r} (ha : AnalyticAt ℂ F (0,y₀))
    (hy : Tendsto y l (𝓝 y₀)) (hz : Tendsto (fun x => (z x).im) l atTop) :
    Rapid l (fun x => Real.sqrt (z x).im) (fun x => F (disk (z x),y x) - F (0,y x)) := by
  obtain ⟨M,U,hU,hM⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  have hf := (disk_zero hz).prodMk_nhds hy
  have hg := (tendsto_const_nhds (x:=(0:ℂ))).prodMk_nhds hy
  intro k
  have ht := (height_decay hz k).const_mul (M:ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hf.eventually hU,hg.eventually hU] with x hf hg
  have he : ‖F (disk (z x),y x) - F (0,y x)‖ ≤ (M:ℝ) * ‖disk (z x)‖ := by
    simpa using hM.norm_sub_le hf hg
  rw [norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

end
end ZilberPink.Coordinates.BoundaryPositivity
