import ZilberPink.ACDModel

/-!
# Operator bounds from a weight grading

If a linear functional kills all weights below a threshold, its
norm after a diagonal rescaling improves by the corresponding
power of the rescaling parameter.
-/

namespace ZilberPink.Coordinates.WeightDescent

open Set

variable {I ι : Type} [Fintype I] [Fintype ι]

theorem grading_estimate (P : ι → Space I →ₗ[ℂ] Space I) (a : ι → ℤ)
    (hsum : ∀ u, ∑ i, P i u = u) (A : Space I →ₗ[ℂ] Space I) (b : ℤ)
    (hb : ∀ i, a i < b → ∀ u, A (P i u) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 1 ≤ s → ∀ u v, (∀ i, P i v = s ^ a i • P i u) →
      s ^ b * ‖A u‖ ≤ C * ‖v‖ := by
  let L := fun i => LinearMap.toContinuousLinearMap (A.comp (P i))
  refine ⟨∑ i, ‖L i‖,Finset.sum_nonneg fun _ _ => norm_nonneg _,fun s hs u v he => ?_⟩
  have ht : 0 ≤ s := zero_le_one.trans hs
  have h (i : ι) : s ^ b * ‖A (P i u)‖ ≤ ‖L i‖ * ‖v‖ := by
    rcases lt_or_ge (a i) b with ha | ha
    · rw [hb _ ha,norm_zero,mul_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hl : ‖A (P i v)‖ ≤ ‖L i‖ * ‖v‖ := (L i).le_opNorm v
    rw [he,map_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zpow_nonneg ht _)] at hl
    exact (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hs ha) (norm_nonneg _)).trans hl
  have hh : A u = ∑ i, A (P i u) := by rw [← map_sum,hsum]
  rw [hh,Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (zpow_nonneg ht _)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

theorem grading_full (P : ι → Space I →ₗ[ℂ] Space I) (a : ι → ℤ)
    (hsum : ∀ u, ∑ i, P i u = u) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ (s : ℝ), 1 ≤ s → ∀ u v, (∀ i, P i v = s ^ a i • P i u) →
      ‖u‖ ≤ C * s^n * ‖v‖ := by
  obtain ⟨b,hb⟩ := (finite_range a).bddBelow
  let n := b.natAbs
  have hn (i : ι) : -(n:ℤ) ≤ a i := by
    have h := hb (mem_range_self i)
    unfold n
    omega
  obtain ⟨C,hC,h⟩ := grading_estimate P a hsum LinearMap.id (-(n:ℤ))
    (fun i hi => ((hn i).not_gt hi).elim)
  refine ⟨C,n,hC,fun s hs u v he => ?_⟩
  have hh := h s hs u v he
  rw [zpow_neg,zpow_natCast,LinearMap.id_apply] at hh
  have h' := (inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hs) n)).mp hh
  exact h'.trans_eq (by ring)

end ZilberPink.Coordinates.WeightDescent
