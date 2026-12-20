import ZilberPink.SeparatedSpectrumMeasure

/-!
# Almost every small positive increment occurs along a separated power arc
-/

namespace ZilberPink.Separation

open Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section

def FillsInterval (K : Set ℝ) : Prop := ∃ b : ℝ, 0 < b ∧ volume (Ioo 0 b \ K) = 0

theorem FillsInterval.uncountable {K : Set ℝ} (h : FillsInterval K) : ¬ K.Countable := by
  obtain ⟨b,hb,h⟩ := h
  intro hc
  rw [measure_diff_null (hc.measure_zero volume)] at h
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb)).ne' h

private theorem power_fills {K : Set ℝ} {s : ℝ} {m : ℕ} (hs : 0 < s) (hm : 0 < m)
    (hh : ∀ᵐ t : ℝ, t ∈ Ioo 0 (1/32) → (s*t)^m ∈ K) : FillsInterval K := by
  let f := fun t : ℝ => (s*t)^m
  have hf : Differentiable ℝ f := (differentiable_const _).mul differentiable_id |>.pow m
  have h₀ : f 0 = 0 := by simp [f,hm.ne']
  refine ⟨f (1/32),by unfold f;positivity,?_⟩
  have he := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1/32) hf.continuous.continuousOn
  rw [h₀] at he
  let T := {t : ℝ | ¬ (t ∈ Ioo 0 (1/32) → f t ∈ K)}
  have hT : volume T = 0 := ae_iff.mp hh
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf.differentiableOn hT)
  rintro y ⟨hy,hn⟩
  obtain ⟨t,ht,rfl⟩ := he hy
  exact ⟨t,fun h => hn (h ht),rfl⟩

theorem SeparatedOn.power_fills_interval {d m : ℕ} {S : Set (Fin d → ℂ)} {u : ℂ → Fin d → ℂ}
    {K : Set ℝ} (hs : SeparatedOn S (u 0)) (ha : AnalyticAt ℂ u 0) (hm : 0 < m)
    (hv : ∀ᶠ t in 𝓝 (0:ℂ), u t ∈ S ∧
      (SeparatedOn S (u t) → ∀ b ∈ Ioo (0:ℝ) 1, t^m = (b:ℂ) → b ∈ K)) : FillsInterval K := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hv)
  let s := min (r/2) 1
  have hpos : 0 < s := lt_min (half_pos hr) zero_lt_one
  have hsmall : s < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  let g := fun t : ℂ => u (s*t)
  have h₀ : g 0 = u 0 := by simp [g]
  have hrange {z : ℂ} (hz : ‖z‖ ≤ 1) : (s:ℂ)*z ∈ ball 0 r := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
    exact (mul_le_of_le_one_right hpos.le hz).trans_lt hsmall
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := fun t ht =>
    (h (hrange (mem_closedBall_zero_iff.mp ht))).1.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
  have hS : SeparatedOn S (g 0) := by rwa [h₀]
  apply power_fills hpos hm
  filter_upwards [hS.arc_ae hg] with t ht ht'
  have ht₀ : ‖(t:ℂ)‖ ≤ 1/32 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht'.1];exact ht'.2.le
  have hx := (h (hrange (ht₀.trans (by norm_num)))).2
  have hst : 0 < s*t := mul_pos hpos ht'.1
  have hle : s*t < 1 := (mul_le_of_le_one_left ht'.1.le (min_le_right _ _)).trans_lt (ht'.2.trans (by norm_num))
  exact hx.2 (ht ht₀ hx.1) _ ⟨pow_pos hst _,pow_lt_one₀ hst.le hle hm.ne'⟩ (by push_cast;rfl)

end
end ZilberPink.Separation
