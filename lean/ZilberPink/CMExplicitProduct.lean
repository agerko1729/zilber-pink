import ZilberPink.LegendreDeltaNome

/-!
# An explicit bound on the discriminant quotient near the cusp
-/

namespace ZilberPink.Legendre.Delta

open Filter
open scoped Topology
noncomputable section

private def partialProduct (q : ℂ) (n : ℕ) := ∏ i ∈ Finset.range n, (1-q^(i+1))

private theorem partial_bound {q : ℂ} (hq : ‖q‖ ≤ 1/4) (n : ℕ) :
    ‖partialProduct q n - 1‖ ≤ 3*‖q‖*(1-‖q‖^n) := by
  induction n with
  | zero => simp [partialProduct]
  | succ n ih =>
    have hb : ‖partialProduct q n‖ ≤ 3*(1-‖q‖) := by
      have ht := norm_sub_norm_le (partialProduct q n) (1:ℂ)
      rw [norm_one] at ht
      linarith only [ht,ih,hq,mul_nonneg (norm_nonneg q) (pow_nonneg (norm_nonneg q) n)]
    have he : partialProduct q (n+1)-1 =
        (partialProduct q n-1) - partialProduct q n * q^(n+1) := by
      unfold partialProduct
      rw [Finset.prod_range_succ]
      ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_pow]
    refine (add_le_add ih (mul_le_mul_of_nonneg_right hb (by positivity))).trans_eq ?_
    rw [pow_succ]
    ring

theorem norm_unit_bounds {q : ℂ} (hq : ‖q‖ ≤ (1/62)^2) :
    98/100 ≤ ‖unit q‖ ∧ ‖unit q‖ ≤ 102/100 := by
  let v := ∏' i : ℕ, (1-q^(i+1))
  have ht : Tendsto (partialProduct q) atTop (𝓝 v) :=
    (ModularForm.multipliable_one_sub_pow (by linarith)).tendsto_prod_tprod_nat
  have he : ‖v-1‖ ≤ 3/62^2 := by
    apply le_of_tendsto (ht.sub_const 1).norm
    refine .of_forall fun i => (partial_bound (by linarith) i).trans ?_
    linarith only [hq,mul_nonneg (norm_nonneg q) (pow_nonneg (norm_nonneg q) i)]
  have hh := abs_norm_sub_norm_le v (1:ℂ)
  rw [norm_one,abs_le] at hh
  have hlo : 1-3/62^2 ≤ ‖v‖ := by linarith only [he,hh.1]
  have hhi : ‖v‖ ≤ 1+3/62^2 := by linarith only [he,hh.2]
  change 98/100 ≤ ‖v^24‖ ∧ ‖v^24‖ ≤ 102/100
  rw [norm_pow]
  exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hlo 24),
    (pow_le_pow_left₀ (norm_nonneg _) hhi 24).trans (by norm_num)⟩

theorem norm_h_bound {z : ℂ} (hz : 0 < z.im) (hq : ‖nome z‖ ≤ 1/62) :
    ‖h z‖ ≤ 4270*‖nome z‖^2 := by
  have h₂ : ‖nome z^2‖ ≤ (1/62)^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hq _
  have h₄ : ‖nome z^4‖ ≤ (1/62)^2 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hq _).trans (by norm_num)
  have hh := (norm_unit_bounds h₂).1
  rw [h_eq hz,norm_div,norm_mul,norm_mul,norm_pow,show ‖(4096:ℂ)‖ = 4096 by norm_num,
    div_le_iff₀ (by linarith : 0 < ‖unit (nome z^2)‖)]
  have ht : 4096 * ‖unit (nome z^4)‖ ≤ 4270*‖unit (nome z^2)‖ := by
    linarith only [hh,(norm_unit_bounds h₄).2]
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖nome z‖)]

end
end ZilberPink.Legendre.Delta
