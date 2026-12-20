import ZilberPink.ACHExtension

/-!
# Keeping the order in products of bounded matrix germs
-/

namespace ZilberPink.Coordinates.FlagDegree

open Matrix Filter HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r n m : ℕ} {F G : ℂ → Mat r}

def Mild (F : ℂ → Mat r) (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j, ‖t‖^n * ‖F t i j‖ ≤ C

theorem Mild.congr (h : Mild F n) (he : F =ᶠ[𝓝[≠] 0] G) : Mild G n := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,(h.and he).mono fun _ ht => ht.2 ▸ ht.1⟩

theorem Mild.of_continuous (h : ContinuousAt F 0) : Mild F 0 := by
  refine ⟨‖F 0‖+1,by positivity,?_⟩
  filter_upwards [(h.norm.eventually_lt_const (lt_add_one _)).filter_mono nhdsWithin_le_nhds] with t ht i j
  rw [pow_zero,one_mul]
  exact ((norm_le_pi_norm (F t i) j).trans (norm_le_pi_norm (F t) i)).trans ht.le

theorem Mild.mono (h : Mild F n) (hn : n ≤ m) : Mild F m := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_disk] with t ht hu i j
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hu.2.le hn)
    (norm_nonneg _)).trans (ht i j)

theorem Mild.mul (h : Mild F n) (g : Mild G m) : Mild (fun t => F t * G t) (n+m) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨(r:ℝ)*(C*D),by positivity,?_⟩
  filter_upwards [h,g] with t ht hg i j
  rw [mul_apply]
  calc
    _ ≤ ‖t‖^(n+m) * ∑ k, ‖F t i k * G t k j‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ _ : Fin r, C*D := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [pow_add,norm_mul,mul_mul_mul_comm]
      exact mul_le_mul (ht i k) (hg k j) (by positivity) hC
    _ = _ := by simp

theorem tendsto_div_puncture {a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun t => t/a) (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : ContinuousAt (fun t => t/a) 0 := continuousAt_id.div_const _
    simpa only [zero_div] using h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_ne_zero ht ha

theorem Mild.scale (h : Mild F n) {a : ℂ} (ha : a ≠ 0) : Mild (fun t => F (t/a)) n := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨‖a‖^n*C,by positivity,?_⟩
  filter_upwards [(tendsto_div_puncture ha).eventually h] with t ht i j
  rw [show ‖t‖ = ‖a‖*‖t/a‖ by rw [← norm_mul,mul_div_cancel₀ _ ha],mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht i j) (by positivity)

theorem log_small (n : ℕ) : ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖t‖*‖logCoord t‖^n ≤ 1 := by
  have h := (logCoord_growth (l := 𝓝[≠] (0:ℂ)) (t := id) nhdsWithin_le_nhds self_mem_nhdsWithin).small n
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with t ht
  simpa only [id_eq,Function.comp_apply,norm_mul,norm_pow] using (mem_ball_zero_iff.mp ht).le

end
end ZilberPink.Coordinates.FlagDegree
