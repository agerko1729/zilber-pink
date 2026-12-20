import ZilberPink.DiskFlowPrimitive

/-!
# Summing the local solutions to give a normalized fundamental matrix
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace DiskFlow

open Metric
variable {r : ℕ} {x : ℂ} {R K : ℝ} {A : ℂ → Mat r}

theorem exists_sum (ha : DifferentiableOn ℂ A (ball x R)) (hp : 0 < R)
    (hk : ∀ z ∈ ball x R, ‖A z‖ ≤ K) (hl : K * R < 1) :
    ∃ F : ℂ → Mat r, F x = 1 ∧ ∀ z ∈ ball x R, HasDerivAt F (A z * F z) z := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hk x (mem_ball_self hp))
  let f := series A x R
  let F := fun z => 1 + ∑' n, f (n+1) z
  have hs := (summable_geometric_of_lt_one (mul_nonneg hK hp.le) hl).mul_right ‖(1:Mat r)‖
  have h₀ (n : ℕ) : f (n+1) x = 0 := (next ha n).1
  have hb (n z) (hz : z ∈ ball x R) : ‖A z * f n z‖ ≤ K * ((K*R)^n * ‖(1:Mat r)‖) :=
    (norm_mul_le _ _).trans (mul_le_mul (hk z hz) (bound ha hp hk n z hz) (norm_nonneg _) hK)
  refine ⟨F,by simp only [F,h₀,tsum_zero,add_zero],fun z hz => ?_⟩
  have hm : Summable (fun n => f n z) := hs.of_norm_bounded fun n => bound ha hp hk n z hz
  have hh : HasDerivAt (fun t => ∑' n, f (n+1) t) (∑' n, A z * f n z) z :=
    hasDerivAt_tsum_of_isPreconnected (hs.mul_left K) isOpen_ball (convex_ball x R).isPreconnected
      (fun n => (next ha n).2) hb (mem_ball_self hp) (show Summable (fun n => f (n+1) x) by simp only [h₀,summable_zero]) hz
  rw [hm.tsum_mul_left,hm.tsum_eq_zero_add] at hh
  exact hh.const_add 1

theorem exists_near (h : AnalyticAt ℂ A x) :
    ∃ F : ℂ → Mat r, F x = 1 ∧ ∀ᶠ z in 𝓝 x, HasDerivAt F (A z * F z) z := by
  let K := ‖A x‖ + 1
  have hk : 0 < K := by dsimp [K];positivity
  obtain ⟨R,hR,he⟩ := Metric.mem_nhds_iff.mp
    (h.eventually_analyticAt.and (h.continuousAt.norm.eventually_lt_const (lt_add_one _)))
  let S := min R ((1/2)/K)
  have hs : 0 < S := lt_min hR (div_pos (by norm_num) hk)
  have hu : ball x S ⊆ ball x R := ball_subset_ball (min_le_left _ _)
  have hl : K*S < 1 := by
    rw [mul_comm]
    exact ((le_div_iff₀ hk).mp (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨F,h₀,hF⟩ := exists_sum (fun z hz => (he (hu hz)).1.differentiableAt.differentiableWithinAt)
    hs (fun z hz => (he (hu hz)).2.le) hl
  exact ⟨F,h₀,Filter.mem_of_superset (ball_mem_nhds x hs) hF⟩

end DiskFlow
end
end ZilberPink.Fuchsian
