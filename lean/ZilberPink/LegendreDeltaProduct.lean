import ZilberPink.LegendreDeltaNome

/-!
# Truncating the Euler product at a prescribed power
-/

namespace ZilberPink.Legendre.Delta

open Filter Set
open scoped Topology
noncomputable section

private def part (q : ℂ) (n : ℕ) := ∏ i ∈ Finset.range n, (1-q^(i+1))

private def full (q : ℂ) := ∏' i : ℕ, (1-q^(i+1))

private theorem part_succ (q : ℂ) (n : ℕ) : part q (n+1) = part q n * (1-q^(n+1)) :=
  Finset.prod_range_succ _ _

variable {q : ℂ} (hq : ‖q‖ ≤ 1/2)

include hq in
private theorem norm_part (n : ℕ) : ‖part q n‖ ≤ 3 := by
  have h (j : ℕ) : ‖part q j‖ * (1+2*‖q‖^j) ≤ 3 := by
    induction j with
    | zero => norm_num [part]
    | succ j ih =>
      have he : 2 * ‖q‖^(j+1) ≤ ‖q‖^j := by
        rw [pow_succ]
        nlinarith [mul_nonneg (pow_nonneg (norm_nonneg q) j) (sub_nonneg.mpr hq)]
      have hh : 2 * ‖q‖^(j+1) ≤ 1 :=
        he.trans (pow_le_one₀ (norm_nonneg _) (by linarith))
      have hu : (1+‖q‖^(j+1))*(1+2*‖q‖^(j+1)) ≤ 1 + 2*‖q‖^j := by
        nlinarith [mul_nonneg (pow_nonneg (norm_nonneg q) (j+1)) (sub_nonneg.mpr hh)]
      rw [part_succ,norm_mul,mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) ih
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hu
      simpa only [norm_one,norm_pow] using norm_sub_le (1:ℂ) (q^(j+1))
  exact (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (by positivity))).trans (h n)

include hq in
private theorem norm_full_sub (n : ℕ) : ‖full q - part q n‖ ≤ 6*‖q‖^(n+1) := by
  have h (j : ℕ) (hj : n ≤ j) : ‖part q j - part q n‖ + 6*‖q‖^(j+1) ≤ 6*‖q‖^(n+1) := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      have he : ‖part q (j+1) - part q n‖ ≤ ‖part q j - part q n‖ + 3*‖q‖^(j+1) := by
        rw [part_succ,show part q j * (1-q^(j+1)) - part q n =
          (part q j - part q n) - part q j * q^(j+1) by ring]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul,norm_pow]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (norm_part hq j) (by positivity)) _
      rw [pow_succ ‖q‖ (j+1)]
      nlinarith [mul_nonneg (pow_nonneg (norm_nonneg q) (j+1)) (sub_nonneg.mpr hq)]
  have ht : Tendsto (part q) atTop (𝓝 (full q)) :=
    (ModularForm.multipliable_one_sub_pow (by linarith)).tendsto_prod_tprod_nat
  refine le_of_tendsto (ht.sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  exact (le_add_of_nonneg_right (by positivity)).trans (h j hj)

private theorem diff_asymptotic (n : ℕ) :
    Tendsto (fun q : ℂ => (full q - part q n) / q^n) (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun q : ℂ => 6*‖q‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun q : ℂ => 6*‖q‖) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2)),
    self_mem_nhdsWithin] with q hq hn
  have h := norm_full_sub (mem_ball_zero_iff.mp hq).le n
  rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hn) _)]
  simpa only [pow_succ',mul_assoc] using h

theorem unit_asymptotic (n : ℕ) :
    Tendsto (fun q : ℂ => (unit q - (∏ i ∈ Finset.range n, (1-q^(i+1)))^24) / q^n)
      (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto full (𝓝[≠] 0) (𝓝 (full 0)) :=
    (ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt
      (Metric.ball_mem_nhds _ zero_lt_one)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun q => part q n) (𝓝[≠] 0) (𝓝 (part 0 n)) :=
    ((show Continuous (fun q => part q n) by unfold part; fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  have h (k : ℕ) : Tendsto (fun q : ℂ => (full q ^ k - part q n ^ k) / q^n) (𝓝[≠] 0) (𝓝 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := (ih.mul ht).add ((hp.pow k).mul (diff_asymptotic n))
      rw [zero_mul,mul_zero,add_zero] at he
      apply he.congr'
      exact .of_forall fun _ => by dsimp; ring
  exact h 24

end
end ZilberPink.Legendre.Delta
