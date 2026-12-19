import ZilberPink.DiskObstructionDet

/-!
# The resultant estimate with a gain from its first rows
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

private theorem sum_weights {k q : ℕ} (h : q ≤ k) (A B : ℝ) :
    (∑ i : Fin k, (A - if i.val < q then B else 0)) = k*A - q*B := by
  rw [Finset.sum_sub_distrib]
  have ht : (∑ i : Fin k, if i.val < q then B else 0) = q*B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < q then B else 0), ← Finset.sum_filter]
    have : (Finset.range k).filter (fun i => i < q) = Finset.range q := by ext i; simp; omega
    simp [this]
  simp [ht]

theorem resultant_bound {s q m : ℕ} (hq : q ≤ s) (hs : s ≤ m)
    {p : Polynomial ℂ} (hp : p.natDegree ≤ m) {A D : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, ‖p.coeff i‖ ≤ Real.exp A)
    (hd : ∀ i ≤ q, 0 < q → ‖p.coeff i‖ ≤ Real.exp (-D)) :
    ‖p.resultant p.derivative s (s-1)‖ ≤ Real.exp (4*(m:ℝ)^2 + 2*m*(m+A) - q*D) := by
  let k := s+(s-1)
  have hk : (k:ℝ) ≤ 2*m := by exact_mod_cast (show k ≤ 2*m by omega)
  have hu : ∀ i j : Fin k, ‖sylvester p p.derivative s (s-1) i j‖ ≤
      Real.exp ((m:ℝ) + A - if i.val < q then D else 0) := by
    intro i j
    rcases row p s i j with he|⟨a,ha,he⟩
    · rw [he,norm_zero]; positivity
    have hh : ‖p.coeff a‖ ≤ Real.exp (A - if i.val < q then D else 0) := by
      split_ifs with hq'
      · exact (hd _ (by omega) (by omega)).trans (Real.exp_le_exp.mpr (by linarith))
      simpa using h a
    rw [add_sub_assoc,Real.exp_add]
    rcases he with he|he
    · rw [he]
      exact hh.trans (le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)))
    rw [he,norm_mul,Complex.norm_natCast,mul_comm]
    rcases le_or_gt a m with ham|ham
    · exact mul_le_mul ((Nat.cast_le.mpr ham).trans (le_trans (le_add_of_nonneg_right zero_le_one)
        (Real.add_one_le_exp _))) hh (norm_nonneg _) (Real.exp_nonneg _)
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt ham),norm_zero,mul_zero]
    positivity
  have hh := row_bound _ _ hu
  rw [sum_weights (show q ≤ k by omega)] at hh
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2
  have h₂ := mul_le_mul_of_nonneg_right hk (show 0 ≤ (m:ℝ)+A by positivity)
  linarith only [h₁,h₂]

end
end ZilberPink.Precision.DiskObstruction
