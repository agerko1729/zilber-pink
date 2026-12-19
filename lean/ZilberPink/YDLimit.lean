import ZilberPink.YDDistribution
import ZilberPink.YDPositive
import ZilberPink.YDDirectional

/-!
# Passing a weak Laplacian inequality to a pointwise limit
-/

namespace ZilberPink.Energy.Weak

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

noncomputable section

variable {U B : Set ℂ} {u q : ℂ → ℝ}

def Nonnegative (U : Set ℂ) (u : ℂ → ℝ) : Prop :=
  ∀ q : ℂ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ U →
    (∀ x, 0 ≤ q x) → (∫ x, fderiv ℝ q x (gradient u x)) ≤ 0

theorem nonnegative_of_lap (hU : IsOpen U) (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hn : ∀ x ∈ U, 0 ≤ lap u x) : Nonnegative U u := by
  intro q hq hc ht hpos
  let B := tsupport q
  have hB : IsCompact B := hc
  have hq' := ((hq.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn :
    LocallyLipschitzOn U q)
  have hd (v : ℂ) : LocallyLipschitzOn U (partialDeriv v u) := by
    intro x hx
    have hd : ContDiffAt ℝ 1 (partialDeriv v u) x :=
      ((hu x hx).fderiv_right (by norm_num)).clm_apply contDiffAt_const
    obtain ⟨K,T,hT,hK⟩ := hd.exists_lipschitzOnWith
    exact ⟨K,T,nhdsWithin_le_nhds hT,hK⟩
  have he (v : ℂ) : (∫ x in B, partialDeriv v (partialDeriv v u) x * q x) =
      -(∫ x in B, partialDeriv v q x * partialDeriv v u x) :=
    directional_parts hU hB ht (hd v) hq' Subset.rfl v
  have hi (v : ℂ) := partial_integrable hU hB ht (hd v) hq'.continuousOn v
  have hi' (v : ℂ) := partial_integrable hU hB ht hq' (hd v).continuousOn v
  have hnn : 0 ≤ ∫ x in B, lap u x * q x := setIntegral_nonneg hB.isClosed.measurableSet
    fun x hx => mul_nonneg (hn x (ht hx)) (hpos x)
  simp_rw [lap,add_mul] at hnn
  rw [integral_add (hi 1) (hi Complex.I),he,he] at hnn
  rw [← pair_on (show tsupport q ⊆ B from Subset.rfl)]
  simp_rw [pair_directions,mul_comm (partialDeriv 1 u _),mul_comm (partialDeriv Complex.I u _)]
  rw [integral_add (hi' 1) (hi' Complex.I)]
  linarith

theorem nonnegative_limit (hU : IsOpen U) (hu : LocallyLipschitzOn U u) {g : ℕ → ℂ → ℝ}
    (hg : ∀ n, LocallyLipschitzOn U (g n)) (hs : ∀ n, Nonnegative U (g n))
    (ht : ∀ x ∈ U, Tendsto (fun n => g n x) atTop (𝓝 (u x)))
    (hb : ∀ B, IsCompact B → B ⊆ U → ∃ M, ∀ n x, x ∈ B → ‖g n x‖ ≤ M) :
    Nonnegative U u := by
  intro q hq hc hsub hp
  let B := tsupport q
  have hB : IsCompact B := hc
  obtain ⟨M,hM⟩ := hb B hB hsub
  have hl := (smooth_lap hq).continuous
  have hme := hB.isClosed.measurableSet
  have hi : IntegrableOn (fun x => ‖lap q x‖ * M) B := (hl.norm.mul continuous_const).continuousOn.integrableOn_compact hB
  have hv : Tendsto (fun n => ∫ x in B, lap q x * g n x) atTop (𝓝 (∫ x in B, lap q x * u x)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (hl.continuousOn.mul ((hg n).continuousOn.mono hsub)).aestronglyMeasurable hme) hi ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem hme] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM n x hx) (norm_nonneg _)
    · exact (ae_restrict_mem hme).mono fun x hx => (ht x (hsub hx)).const_mul _
  rw [← neg_nonneg,test_parts hU hB hsub hu hq Subset.rfl]
  refine ge_of_tendsto hv (.of_forall fun n => ?_)
  rw [← test_parts hU hB hsub (hg n) hq Subset.rfl,neg_nonneg]
  exact hs n q hq hc hsub hp

variable {δ y : ℝ}


private def clip (δ y : ℝ) : ℝ := y/(1-δ*y)
private def slope (δ y : ℝ) : ℝ := 1/(1-δ*y)^2

private theorem den (hδ : 0 < δ) (hy : y ≤ 0) : 1 ≤ 1 - δ*y := by
  linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hy]

private theorem clipped_bound (hδ : 0 < δ) (hy : y ≤ 0) :
    ‖clip δ y‖ ≤ 1/δ ∧ ‖clip δ y‖ ≤ ‖y‖ := by
  have hp := zero_lt_one.trans_le (den hδ hy)
  rw [clip,norm_div,Real.norm_of_nonneg hp.le,Real.norm_eq_abs,abs_of_nonpos hy]
  exact ⟨(div_le_div_iff₀ hp hδ).mpr (by linarith), div_le_self (neg_nonneg.mpr hy) (den hδ hy)⟩

private theorem derivative_clip (hδ : 0 < δ) (hy : y ≤ 0) : HasDerivAt (clip δ) (slope δ y) y := by
  have hp := zero_lt_one.trans_le (den hδ hy)
  have hd := (hasDerivAt_id' y).fun_div (((hasDerivAt_id' y).const_mul δ).const_sub 1) hp.ne'
  convert hd using 1
  unfold slope
  ring

private theorem derivative_slope (hδ : 0 < δ) (hy : y ≤ 0) :
    HasDerivAt (slope δ) (2*δ/(1-δ*y)^3) y := by
  have hp := zero_lt_one.trans_le (den hδ hy)
  have hd := (hasDerivAt_const y (1:ℝ)).fun_div ((((hasDerivAt_id' y).const_mul δ).const_sub 1).fun_pow 2)
    (pow_ne_zero _ hp.ne')
  convert hd using 1
  field_simp
  ring

private theorem local_clip (hδ : 0 < δ) (hu : LocallyLipschitzOn U u) (hn : ∀ x ∈ U, u x ≤ 0) :
    LocallyLipschitzOn U (clip δ ∘ u) := by
  refine local_comp hu fun x hx => ?_
  have hp := zero_lt_one.trans_le (den hδ (hn x hx))
  exact contDiffAt_id.div (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) hp.ne'

private theorem clipped (hU : IsOpen U) (hδ : 0 < δ) (hm : Measurable u) (hu : LocallyLipschitzOn U u)
    (hn : ∀ x ∈ U, u x ≤ 0) (hs : Nonnegative U u) : Nonnegative U (clip δ ∘ u) := by
  obtain ⟨μ,hμ⟩ := exists_laplacian hU hu hs
  let α := slope δ ∘ u
  let p := fun x => fderiv ℝ α x (gradient u x)
  have ha : Measurable α := measurable_const.div ((measurable_const.sub (measurable_const.mul hm)).pow_const 2)
  have hl : LocallyLipschitzOn U α := by
    refine local_comp hu fun x hx => ?_
    have hp := zero_lt_one.trans_le (den hδ (hn x hx))
    exact contDiffAt_const.div ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).pow 2) (pow_ne_zero _ hp.ne')
  have h : Laplacian U (clip δ ∘ u) (weighted μ α + weighted volume p) := by
    refine hμ.product hU ha hl (fun _ _ => div_nonneg zero_le_one (sq_nonneg _))
      (measurable_gradient _) (measurable_pair α (measurable_gradient u)) fun B hB hsub => ?_
    filter_upwards [(bounds_on_compact hU hu hB hsub).2,ae_restrict_mem hB.isClosed.measurableSet] with x hd hx
    have hx' := hn x (hsub hx)
    refine ⟨gradient_comp hd (derivative_clip hδ hx'),rfl,?_⟩
    have hp := zero_lt_one.trans_le (den hδ hx')
    unfold p α
    rw [((derivative_slope hδ hx').comp_hasFDerivAt x hd.hasFDerivAt).fderiv,
      ContinuousLinearMap.smul_apply,smul_eq_mul,← inner_gradient_left hd,real_inner_self_eq_norm_sq]
    positivity
  intro q hq hc ht hp
  rw [← neg_nonneg,← h.parts q hq hc ht]
  exact integral_nonneg hp

/-- Use the increasing convex map s ↦ s/(1-δs) to pass to
the limit at fixed δ, then let δ approach zero. -/
theorem nonnegative_of_nonpos_limit (hU : IsOpen U) (hu : LocallyLipschitzOn U u)
    {g : ℕ → ℂ → ℝ} (hm : ∀ n, Measurable (g n)) (hg : ∀ n, LocallyLipschitzOn U (g n))
    (hn : ∀ n x, x ∈ U → g n x ≤ 0) (hs : ∀ n, Nonnegative U (g n))
    (ht : ∀ x ∈ U, Tendsto (fun n => g n x) atTop (𝓝 (u x))) : Nonnegative U u := by
  have hp (x : ℂ) (hx : x ∈ U) : u x ≤ 0 := le_of_tendsto (ht x hx) (.of_forall fun n => hn n x hx)
  have hh (δ : ℝ) (hδ : 0 < δ) : Nonnegative U (clip δ ∘ u) := by
    refine nonnegative_limit hU (local_clip hδ hu hp) (fun n => local_clip hδ (hg n) (hn n))
      (fun n => clipped hU hδ (hm n) (hg n) (hn n) (hs n)) ?_ ?_
    · exact fun x hx => (derivative_clip hδ (hp x hx)).continuousAt.tendsto.comp (ht x hx)
    · exact fun _ _ hsub => ⟨1/δ,fun n x hx => (clipped_bound hδ (hn n x (hsub hx))).1⟩
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have hd' : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine nonnegative_limit hU hu (fun n => local_clip (hd n) hu hp) (fun n => hh _ (hd n)) ?_ ?_
  · intro x _
    have h : ContinuousAt (fun δ => clip δ (u x)) 0 :=
      continuousAt_const.div (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (by simp)
    simpa only [comp_def,clip,zero_mul,sub_zero,div_one] using h.tendsto.comp hd'
  · intro B hB hsub
    obtain ⟨M,hM⟩ := hB.exists_bound_of_continuousOn (hu.continuousOn.mono hsub)
    exact ⟨M, fun n x hx => (clipped_bound (hd n) (hp x (hsub hx))).2.trans (hM x hx)⟩

/-- Smooth subharmonic negative reciprocals suffice. No uniform
positive lower bound for the approximating energies is required. -/
theorem flux_of_pointwise_limit {e : ℂ → ℝ} {E : ℕ → ℂ → ℝ}
    (hU : IsOpen U) (he : LocallyLipschitzOn U e) (hm : Measurable e) (hp : ∀ x ∈ U, 0 < e x)
    (hE : ∀ n, Measurable (E n)) (hpos : ∀ n x, x ∈ U → 0 < E n x)
    (hc : ∀ n x, x ∈ U → ContDiffAt ℝ 2 (reciprocal ∘ E n) x)
    (hs : ∀ n x, x ∈ U → 0 ≤ lap (reciprocal ∘ E n) x)
    (ht : ∀ x ∈ U, Tendsto (fun n => E n x) atTop (𝓝 (e x))) :
    ∃ μ : Measure ℂ, Laplacian U (reciprocal ∘ e) μ ∧
      Laplacian U (potential ∘ e) (potentialMeasure e μ) ∧
      weighted volume (density e) ≤ potentialMeasure e μ := by
  have hu : LocallyLipschitzOn U (reciprocal ∘ e) :=
    local_comp he fun x hx => contDiffAt_const.div contDiffAt_id (hp x hx).ne'
  have hg (n : ℕ) : LocallyLipschitzOn U (reciprocal ∘ E n) := by
    intro x hx
    obtain ⟨K,T,hT,hK⟩ := ((hc n x hx).of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)).exists_lipschitzOnWith
    exact ⟨K,T,nhdsWithin_le_nhds hT,hK⟩
  have hsign : Nonnegative U (reciprocal ∘ e) :=
    nonnegative_of_nonpos_limit hU hu (fun n => measurable_const.div (hE n)) hg
      (fun n x hx => div_nonpos_of_nonpos_of_nonneg (by norm_num) (hpos n x hx).le)
      (fun n => nonnegative_of_lap hU (hc n) (hs n))
      (fun x hx => (hasDerivAt_reciprocal (hp x hx)).continuousAt.tendsto.comp (ht x hx))
  obtain ⟨μ,hμ⟩ := exists_laplacian hU hu hsign
  exact ⟨μ,hμ,potential_laplacian hU hm he hp hμ,density_le e μ⟩

end
end ZilberPink.Energy.Weak
