import ZilberPink.ABJBound

/-!
# A uniform bound on the mean order under full rank
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Frobenius

theorem weight_le_of_vanishing {Q : Type} [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    {k : ℕ} (F : Q →ₗ[ℂ] (Vec k → ℂ)) {m : ℕ} (hm : vanishing F (m+1) = ⊥) (n : ℕ) :
    weight F n ≤ m * finrank ℂ Q := by
  have h (j) : weight F j ≤ min j m * finrank ℂ Q := by
    induction j with
    | zero => simp [weight]
    | succ j ih =>
      rw [weight,Finset.sum_range_succ]
      change weight F j + _ ≤ _
      by_cases hj : j < m
      · rw [min_eq_left hj.le] at ih
        rw [min_eq_left (Nat.succ_le_of_lt hj),Nat.succ_mul]
        exact Nat.add_le_add ih (vanishing F (j+1)).finrank_le
      have he : vanishing F (j+1) = ⊥ := bot_unique
        ((vanishing_antitone F (Nat.succ_le_succ (Nat.le_of_not_gt hj))).trans_eq hm)
      rw [he,finrank_bot,add_zero,min_eq_right (by omega)]
      exact ih.trans (Nat.mul_le_mul_right _ (min_le_right _ _))
  exact (h n).trans (Nat.mul_le_mul_right _ (min_le_right _ _))

theorem linearBound_of_rank {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {φ : Vec k → Mat r} (hB : B.det ≠ 0) (hφ : ∀ᶠ t in 𝓝 0, φ t ∈ pointGroup w a B)
    (ha : AnalyticAt ℂ φ 0)
    (hr : finrank ℂ (lieSpace (rational_pointGroup w a B hB)) ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range)
    (l n : ℕ) : LinearBound (pathDegree w a (r*r)) l n (pointGroup w a B) φ := by
  have h := weight_le_of_vanishing _ (vanishing_eq_bot_of_rank hB hφ ha hr l) n
  unfold LinearBound
  rw [mul_comm l] at h
  exact_mod_cast h

end
end ZilberPink.Coordinates.Jets
