import ZilberPink.NBGerm

/-!
# Bounded functions on the punctured complex line

Invert around a point of low value. A polynomial vanishes
at the deleted points in the inverted coordinate and at
infinity. Multiplying its norm by a large exponential of
the bounded function extends continuously across those
points and permits comparison on a compact disk.
-/

namespace ZilberPink.Coordinates

open Set Metric Filter
open scoped Topology

namespace PuncturedLine

variable {u : ℂ → ℝ} {D : Finset ℂ}

private noncomputable def factor (D : Finset ℂ) (a w : ℂ) : ℂ :=
  w * ∏ p ∈ D, (a * w + 1 - p * w)

private theorem analytic_factor (D : Finset ℂ) (a w : ℂ) : AnalyticAt ℂ (factor D a) w := by
  apply analyticAt_id.fun_mul
  exact Finset.analyticAt_fun_prod _ fun _ _ =>
    ((analyticAt_const.fun_mul analyticAt_id).add analyticAt_const).sub (analyticAt_const.fun_mul analyticAt_id)

private theorem factor_ne (D : Finset ℂ) (a w : ℂ) :
    factor D a w ≠ 0 ↔ w ≠ 0 ∧ a + w⁻¹ ∉ D := by
  by_cases h : w = 0
  · simp [factor, h]
  have he (p : ℂ) : a * w + 1 - p * w = (a + w⁻¹ - p) * w := by
    rw [sub_mul, add_mul, inv_mul_cancel₀ h]
  simp only [factor, mul_ne_zero_iff, Finset.prod_ne_zero_iff, he, sub_ne_zero]
  exact ⟨fun ⟨_, h'⟩ => ⟨h, fun hp => (h' _ hp).1 rfl⟩,
    fun ⟨_, h'⟩ => ⟨h, fun p hp => ⟨fun he => h' (he.symm ▸ hp), h⟩⟩⟩

private theorem weighted_boundary (hc : ∀ x ∉ D, ContinuousAt u x)
    (hb : ∃ M, ∀ x ∉ D, u x ≤ M) (hm : ∀ x ∉ D, MaximumGerm u x) (a : ℂ)
    {A R : ℝ} (hA : 0 < A) (hR : 0 < R) {x : ℂ} (hx : x ∈ closedBall 0 R) (hn : factor D a x ≠ 0) :
    ∃ z : ℂ, ‖z‖ = R ∧ Real.exp (A * u (a + x⁻¹)) * ‖factor D a x‖ ≤
      Real.exp (A * u (a + z⁻¹)) * ‖factor D a z‖ := by
  let g := factor D a
  let f := fun w : ℂ => a + w⁻¹
  let F := fun w => Real.exp (A * u (f w)) * ‖g w‖
  obtain ⟨M, hM⟩ := hb
  have hg (w) : AnalyticAt ℂ g w := analytic_factor D a w
  have hbd (w) : F w ≤ Real.exp (A * M) * ‖g w‖ := by
    by_cases h : g w = 0
    · simp [F, h]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM _ ((factor_ne ..).mp h).2) hA.le))
      (norm_nonneg _)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro w
    have ht := (hg w).continuousAt.norm
    by_cases h : g w = 0
    · have he : F w = 0 := by simp [F, h]
      have hv : ContinuousAt (fun t => Real.exp (A * M) * ‖g t‖) w := continuousAt_const.mul ht
      rw [ContinuousAt, he]
      apply squeeze_zero (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hbd
      simpa only [h, norm_zero, mul_zero] using hv.tendsto
    obtain ⟨h₁, h₂⟩ := (factor_ne D a w).mp h
    have hf : ContinuousAt f w := continuousAt_const.add (continuousAt_inv₀ h₁)
    have hu : ContinuousAt (u ∘ f) w := (hc (f w) h₂).comp hf
    have hh : ContinuousAt (fun z => A * u (f z)) w := continuousAt_const.mul hu
    exact (Real.continuous_exp.continuousAt.comp hh).mul ht
  have h₀ : F 0 = 0 := by simp [F, g, factor]
  have hp : 0 < F x := mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hn)
  apply exists_boundary_max hR hF h₀ hx hp
  intro w hw hmax
  have h : g w ≠ 0 := by
    intro he
    simp [F, he] at hw
  obtain ⟨h₁, h₂⟩ := (factor_ne D a w).mp h
  exact ((hm _ h₂).inverse a h₁).weighted (hg w) h hA hmax

private theorem dominates {K c b m : ℝ} (hK : 0 < K) (hc : 0 < c) (hm : m < b) :
    ∃ A : ℝ, 0 < A ∧ Real.exp (A * m) * K < Real.exp (A * b) * c := by
  let A := (K / c) / (b - m)
  have hA : 0 < A := div_pos (div_pos hK hc) (sub_pos.mpr hm)
  refine ⟨A, hA, ?_⟩
  have he : A * (b - m) = K / c := div_mul_cancel₀ _ (sub_ne_zero.mpr hm.ne')
  have hl : K / c < Real.exp (A * (b - m)) := by
    rw [he]
    linarith only [Real.add_one_le_exp (K / c)]
  have ht := mul_lt_mul_of_pos_left ((div_lt_iff₀ hc).mp hl) (Real.exp_pos (A * m))
  rwa [← mul_assoc, ← Real.exp_add, show A * m + A * (b - m) = A * b by ring] at ht

theorem value_le (hc : ∀ x ∉ D, ContinuousAt u x) (hb : ∃ M, ∀ x ∉ D, u x ≤ M)
    (hm : ∀ x ∉ D, MaximumGerm u x) {x a : ℂ} (hx : x ∉ D) (ha : a ∉ D) : u x ≤ u a := by
  by_contra! hlt
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hlt
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp ((hc a ha).eventually_lt continuousAt_const hm₁)
  let w := (x - a)⁻¹
  have hw : w ≠ 0 := inv_ne_zero (sub_ne_zero.mpr fun he => hlt.ne' (congrArg u he))
  have heq : a + w⁻¹ = x := by simp [w]
  have hn : factor D a w ≠ 0 := (factor_ne D a w).mpr ⟨hw, heq.symm ▸ hx⟩
  obtain ⟨R, h₁, h₂⟩ : ∃ R : ℝ, ‖w‖ < R ∧ δ⁻¹ < R :=
    ⟨max ‖w‖ δ⁻¹ + 1, (le_max_left ..).trans_lt (lt_add_one _), (le_max_right ..).trans_lt (lt_add_one _)⟩
  have hR : 0 < R := (norm_nonneg _).trans_lt h₁
  have hw' : w ∈ closedBall 0 R := by simpa using h₁.le
  have hcont : Continuous (fun z => ‖factor D a z‖) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_factor D a z).continuousAt.norm
  obtain ⟨t, _, ht⟩ := (isCompact_closedBall 0 R).exists_isMaxOn ⟨w, hw'⟩ hcont.continuousOn
  have hK : 0 < ‖factor D a t‖ := (norm_pos_iff.mpr hn).trans_le (ht hw')
  obtain ⟨A, hA, hd⟩ := dominates hK (norm_pos_iff.mpr hn) hm₂
  obtain ⟨z, hz, hmax⟩ := weighted_boundary hc hb hm a hA hR hw' hn
  have hu : u (a + z⁻¹) < m := by
    apply hnear
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_inv, hz]
    exact (inv_lt_comm₀ hR hδ).mpr h₂
  have hz' : z ∈ closedBall 0 R := by simpa using hz.le
  have hbound := mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.le hA.le))
    (ht hz') (norm_nonneg _) (Real.exp_nonneg _)
  rw [heq] at hmax
  exact hd.not_ge (hmax.trans hbound)

end PuncturedLine

/-- On the complement of finitely many points, harmonic
tests and an upper bound force constancy. No continuity
or boundedness at the deleted points is required. -/
theorem constant_on_punctured_line {D : Finset ℂ} {u : ℂ → ℝ}
    (hc : ∀ x ∉ D, ContinuousAt u x) (hb : ∃ M, ∀ x ∉ D, u x ≤ M)
    (hm : ∀ x ∉ D, ∀ b : ℂ → ℂ, AnalyticAt ℂ b x → IsLocalMax (fun z => u z + (b z).re) x →
      ∀ᶠ z in 𝓝 x, u z + (b z).re = u x + (b x).re)
    {x y : ℂ} (hx : x ∉ D) (hy : y ∉ D) : u x = u y :=
  le_antisymm (PuncturedLine.value_le hc hb hm hx hy) (PuncturedLine.value_le hc hb hm hy hx)

end ZilberPink.Coordinates
