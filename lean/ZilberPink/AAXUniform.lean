import ZilberPink.AAXHalf

/-!
# Uniform local Lie criterion

On a ball independent of the detector line, membership
of the exponential passes to all dyadic subdivisions.
They eventually reach the neighborhood on which the
criterion for the individual group applies.
-/

namespace ZilberPink.Coordinates.Tensor

open Filter NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

theorem eventually_exp_iff_of_formats {r : ℕ} (F : Finset (ℕ × ℕ)) :
    ∀ᶠ X in 𝓝 (0 : Mat r), ∀ (G : Set (Mat r)) (hG : RationalGroup G) (D : LineDetector G),
      (D.m,D.k) ∈ F → (exp X ∈ G ↔ X ∈ lieSpace hG) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (eventually_halve (r := r) F)
  filter_upwards [Metric.ball_mem_nhds _ hε] with X hx G hG D hD
  refine ⟨fun hX => ?_,hG.exp_mem⟩
  let q := (2 : ℂ)⁻¹
  have hq : ‖q‖ < 1 := by norm_num [q]
  let A := fun n : ℕ => q^n • X
  have hsmall (n) : A n ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    have hb := (pow_le_one₀ (norm_nonneg _) hq.le : ‖q‖ ^ n ≤ 1)
    have ha : ‖A n‖ ≤ ‖X‖ := by
      rw [show A n = q^n • X from rfl,norm_smul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg X) hb
    exact ha.trans_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  have hd (n) : A (n+1) + A (n+1) = A n := by
    unfold A
    rw [← add_smul,pow_succ,← mul_add,show q + q = 1 by norm_num [q],mul_one]
  have ha (n) : exp (A n) ∈ G := by
    induction n with
    | zero => simpa only [A,pow_zero,one_smul] using hX
    | succ n ih => exact he (hsmall (n+1)) G D hD (by rwa [hd])
  have ht : Tendsto A atTop (𝓝 0) := by
    simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).smul_const X
  obtain ⟨n,hn⟩ := (ht.eventually hG.eventually_mem_lie_of_exp).exists
  exact ((lieSpace hG).smul_mem_iff (pow_ne_zero n (show q ≠ 0 by norm_num [q]))).mp (hn.mp (ha n))

end
end ZilberPink.Coordinates.Tensor
