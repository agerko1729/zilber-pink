import ZilberPink.RegularSingularRecursion

/-! At every smaller radius the formal gauge has bounded coefficients after weighting by the corresponding powers of the radius. -/

namespace ZilberPink.Fuchsian.RegularSingular

open Set Filter Function Matrix Coordinates LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {A : ℕ → Mat r} {R : ℝ}

private theorem estimate (ha : UnitSpectrum (A 0)) (n : ℕ) :
    (n:ℝ) * ‖coefficients A n‖ ≤
      (∑ i ∈ Finset.range n, ‖A (n-i)‖ * ‖coefficients A i‖) + 2 * ‖A 0‖ * ‖coefficients A n‖ := by
  let X := coefficients A n
  let Y := ∑ i ∈ Finset.range n, A (n-i) * coefficients A i
  have he : (n:ℂ) • X = (Y + A 0 * X) - X * A 0 := by
    rw [show Y = (n:ℂ) • X - A 0 * X + X * A 0 from (recursion ha n).symm]
    abel
  have hh := norm_sub_le (Y + A 0 * X) (X * A 0)
  rw [← he,norm_smul,Complex.norm_natCast] at hh
  have hy : ‖Y‖ ≤ ∑ i ∈ Finset.range n, ‖A (n-i)‖ * ‖coefficients A i‖ :=
    (norm_sum_le ..).trans (Finset.sum_le_sum (fun _ _ => norm_mul_le _ _))
  change _ * ‖X‖ ≤ _ + _ * ‖X‖
  linarith [norm_add_le Y (A 0 * X),norm_mul_le (A 0) X,norm_mul_le X (A 0)]

theorem bounded_coefficients (ha : UnitSpectrum (A 0)) (hR : 0 < R) (hs : Summable (fun i => ‖A i‖ * R^i)) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, ‖coefficients A n‖ * R^n ≤ K := by
  let u := fun i => ‖A i‖ * R^i
  let v := fun i => ‖coefficients A i‖ * R^i
  have hu (i) : 0 ≤ u i := mul_nonneg (norm_nonneg _) (pow_nonneg hR.le i)
  have hv (i) : 0 ≤ v i := mul_nonneg (norm_nonneg _) (pow_nonneg hR.le i)
  obtain ⟨m,hm⟩ := exists_nat_gt ((∑' i, u i) + 2 * ‖A 0‖)
  let K := (∑ i ∈ Finset.range m, v i) + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => hv _) zero_lt_one
  refine ⟨K,hK,?_⟩
  change ∀ n, v n ≤ K
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < m
    · have hn : v n ≤ ∑ i ∈ Finset.range m, v i := Finset.single_le_sum (fun i _ => hv i) (Finset.mem_range.mpr h)
      exact hn.trans (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 from zero_le_one))
    have hn : (∑' i, u i) + 2 * ‖A 0‖ < n := hm.trans_le (Nat.cast_le.mpr (le_of_not_gt h))
    have hj : (∑ i ∈ Finset.range n, u (n-i)) ≤ ∑' i, u i := by
      have hi : InjOn (fun i => n-i) (↑(Finset.range n) : Set ℕ) := by
        intro i hi j hj he
        have := Finset.mem_range.mp hi
        have := Finset.mem_range.mp hj
        change n-i=n-j at he
        omega
      rw [←Finset.sum_image hi]
      exact hs.sum_le_tsum _ fun _ _ => hu _
    have hk : (∑ i ∈ Finset.range n, ‖A (n-i)‖ * ‖coefficients A i‖) * R^n ≤ (∑' i, u i)*K := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hj hK.le)
      rw [Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have he : R^n = R^(n-i) * R^i := by rw [←pow_add,Nat.sub_add_cancel hi'.le]
      rw [he,mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_left (ih _ hi') (hu _)
    have he := mul_le_mul_of_nonneg_right (estimate ha n) (pow_nonneg hR.le n)
    rw [mul_assoc,add_mul,mul_assoc] at he
    change (n:ℝ) * v n ≤ _ + 2 * ‖A 0‖ * v n at he
    by_contra! hc
    have hT : 0 ≤ ∑' i, u i := tsum_nonneg hu
    have h₁ := mul_lt_mul_of_pos_right hn (hK.trans hc)
    have h₂ := mul_le_mul_of_nonneg_left hc.le hT
    linarith

end
end ZilberPink.Fuchsian.RegularSingular
