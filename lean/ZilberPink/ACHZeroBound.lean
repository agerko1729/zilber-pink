import ZilberPink.ACHWeightedTest

/-!
# A boundary bound after removing simple factors

Only positive maxima in the interior matter. The additional factor
at the center is used to absorb growth there.
-/

namespace ZilberPink.Coordinates.WeightedDisk

open Set Filter Metric
open scoped Topology

noncomputable section

variable {q : ℂ → ℝ} {R : ℝ} {x : ℂ}

private theorem boundary (hc : ContinuousOn q (closedBall 0 R))
    (h₀ : q 0 = 0) (hx : ‖x‖ ≤ R) (hp : 0 < q x)
    (hm : ∀ y, ‖y‖ < R → 0 < q y → IsLocalMax q y → ∀ᶠ z in 𝓝 y, q z = q y) :
    ∃ y : ℂ, ‖y‖ = R ∧ q x ≤ q y := by
  have hx' : x ∈ closedBall 0 R := by simpa using hx
  obtain ⟨w,hw,hmax⟩ := (isCompact_closedBall 0 R).exists_isMaxOn ⟨x,hx'⟩ hc
  have hpos := hp.trans_le (hmax hx')
  let S := closedBall 0 R ∩ q ⁻¹' {q w}
  have hs : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  by_contra! hn
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy,he⟩
    change q y = q w at he
    have hi : ‖y‖ < R := lt_of_le_of_ne (by simpa using hy) fun hy' =>
      (hn y hy').not_ge ((hmax hx').trans_eq he.symm)
    have hh : ball (0:ℂ) R ∈ 𝓝 y := isOpen_ball.mem_nhds (by simpa using hi)
    have hl : IsLocalMax q y := by
      filter_upwards [hh] with z hz
      exact (hmax (ball_subset_closedBall hz)).trans_eq he.symm
    filter_upwards [hh,hm y hi (he.symm ▸ hpos) hl] with z hz he'
    exact ⟨ball_subset_closedBall hz,he'.trans he⟩
  have he := IsClopen.eq_univ ⟨hs,ho⟩ (show S.Nonempty from ⟨w,hw,rfl⟩)
  have hz : q 0 = q w := (show 0 ∈ S by rw [he]; trivial).2
  exact hpos.ne (h₀.symm.trans hz)

private def P (S : Finset ℂ) (t : ℂ) : ℂ := ∏ y ∈ S, (t - y)

private theorem analytic_P (S : Finset ℂ) (t : ℂ) : AnalyticAt ℂ (P S) t :=
  Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_id.sub analyticAt_const

private theorem P_ne {S : Finset ℂ} {t : ℂ} (h : t ∉ S) : P S t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hy => sub_ne_zero.mpr fun he => h (he.symm ▸ hy)

private def barrier (q : ℂ → ℝ) (S : Finset ℂ) (t : ℂ) : ℝ :=
  q t * ‖t‖ / ‖P S t‖

private theorem continuous_barrier {S : Finset ℂ} (hS : ∀ t ∈ S, t ≠ 0 ∧ q t = 0)
    (h₀ : ContinuousAt (fun t => q t * ‖t‖) 0)
    (h : ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ R → Test q t) : ContinuousOn (barrier q S) (closedBall 0 R) := by
  intro t ht
  suffices ContinuousAt (barrier q S) t from this.continuousWithinAt
  by_cases hz : t = 0
  · subst t
    exact h₀.div (analytic_P S 0).continuousAt.norm (norm_ne_zero_iff.mpr (P_ne fun h => (hS 0 h).1 rfl))
  have hh := h t hz (by simpa using ht)
  by_cases hy : t ∈ S
  · have hu := hh.divide (hS t hy).2
    have hd := (analytic_P (S.erase t) t).continuousAt.norm
    refine ((hu.mul continuousAt_id.norm).div hd
      (norm_ne_zero_iff.mpr (P_ne (Finset.notMem_erase t S)))).congr_of_eventuallyEq ?_
    refine Eventually.of_forall fun z => ?_
    change q z * ‖z‖ / ‖P S z‖ = q z / ‖z-t‖ * ‖z‖ / ‖P (S.erase t) z‖
    rw [show P S z = (z-t) * P (S.erase t) z from (Finset.mul_prod_erase _ _ hy).symm,
      norm_mul,div_mul_eq_mul_div,div_div]
  exact (hh.continuous.mul continuousAt_id.norm).div (analytic_P S t).continuousAt.norm
    (norm_ne_zero_iff.mpr (P_ne hy))

private theorem barrier_bound {S : Finset ℂ} (hS : ∀ t ∈ S, t ≠ 0 ∧ q t = 0)
    (h₀ : ContinuousAt (fun t => q t * ‖t‖) 0)
    (h : ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ R → Test q t) (hx : x ≠ 0) (hx' : ‖x‖ ≤ R) (hp : 0 < q x) :
    ∃ y : ℂ, ‖y‖ = R ∧ barrier q S x ≤ barrier q S y := by
  have hh : 0 < barrier q S x := div_pos (mul_pos hp (norm_pos_iff.mpr hx))
    (norm_pos_iff.mpr (P_ne fun h => hp.ne' (hS x h).2))
  refine boundary (continuous_barrier hS h₀ h)
    (by simp [barrier]) hx' hh fun y hy hpos hm => ?_
  have hy' : y ≠ 0 := by rintro rfl; simp [barrier] at hpos
  have hP : P S y ≠ 0 := by intro he; simp [barrier,he] at hpos
  have he : barrier q S = fun t => q t * ‖t / P S t‖ := by
    ext t
    simp only [barrier,norm_div,mul_div_assoc]
  rw [he] at hm ⊢
  exact (h y hy' hy.le).max _ (analyticAt_id.div (analytic_P S y) hP) hm

theorem zero_bound {S : Finset ℂ} (hS : ∀ t ∈ S, t ≠ 0 ∧ q t = 0 ∧ ‖t‖ ≤ R)
    (h₀ : ContinuousAt (fun t => q t * ‖t‖) 0)
    (h : ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ 5 * R → Test q t) (hx : x ≠ 0) (hx' : ‖x‖ ≤ R) (hp : 0 < q x) :
    ∃ y : ℂ, ‖y‖ = 5 * R ∧ q x * ‖x‖ * 2 ^ S.card ≤ q y * ‖y‖ := by
  have hR : 0 < R := (norm_pos_iff.mpr hx).trans_le hx'
  obtain ⟨y,hy,he⟩ := barrier_bound (fun t ht => ⟨(hS t ht).1,(hS t ht).2.1⟩) h₀ h hx (by linarith) hp
  have hPx : 0 < ‖P S x‖ := norm_pos_iff.mpr (P_ne fun h => hp.ne' (hS x h).2.1)
  have hd : 2 ^ S.card * ‖P S x‖ ≤ ‖P S y‖ := by
    simp only [P,norm_prod,← Finset.prod_const,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun t ht => ?_
    linarith [norm_sub_le x t,norm_sub_norm_le y t,(hS t ht).2.2]
  have hPy : 0 < ‖P S y‖ := (mul_pos (by positivity) hPx).trans_le hd
  have hh := (div_le_div_iff₀ hPx hPy).mp he
  refine ⟨y,hy,le_of_mul_le_mul_right ?_ hPx⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hd (mul_nonneg hp.le (norm_nonneg _))).trans hh

end
end ZilberPink.Coordinates.WeightedDisk
