import ZilberPink.QPHeight
import ZilberPink.LowPolynomial
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Degree, height, and supremum bounds along a fixed arc
-/

namespace ZilberPink.Separation

open Filter MvPolynomial Metric

variable {d : ℕ}

private theorem eval_bound {k : ℕ} (hk : 3 ≤ k) (hd : d ≤ k)
    {p : MvPolynomial (Fin d) ℂ} (hp : p ∈ Precision.tests (Fin d) k)
    {x : Fin d → ℂ} (hx : ‖x‖ ≤ k) : ‖eval x p‖ ≤ (2 : ℝ) ^ (k ^ 3) := by
  have hD := Precision.degree_le_of_test hp
  have hr : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hv (i) : ‖x i‖ ≤ (k : ℝ) := (norm_le_pi_norm x i).trans hx
  have hR : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have ht := (Precision.polynomial_eval_bounds p (x := x) (y := x) (E := 0)
    (C := 2^(k^2)) hR le_rfl (by positivity) (Precision.coeff_le_of_test hp)
    (fun i => (hv i).trans (by linarith)) (fun i => by linarith [hv i]) (fun _ => by simp)).1
  rw [Fintype.card_fin] at ht
  refine ht.trans ?_
  have hn : k*d + (k^2 + k*k) ≤ k^3 := by
    nlinarith only [Nat.mul_le_mul_left k hd, Nat.mul_le_mul_right (k^2) hk]
  calc
    _ ≤ ((2 : ℝ)^k)^d * ((2:ℝ)^(k^2) * ((2:ℝ)^k)^k) := by
      have hd' : (p.totalDegree : ℝ) ≤ k := by exact_mod_cast hD
      gcongr
      linarith
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hn

theorem affineTests_card {k : ℕ} (hk : 2 ≤ k) :
    (affineTests d k).ncard ≤ 2 ^ (k ^ (10 * (2+d))) := by
  have hc := Precision.tests_card (Fin d) (by omega : 2 ≤ 2*k)
  rw [Fintype.card_fin] at hc
  refine (Set.ncard_le_ncard (affineTests_subset _ _) (Precision.tests_finite _ _)).trans (hc.trans ?_)
  apply Nat.pow_le_pow_right (by decide)
  rw [show 10*(2+d) = 2*(5*(2+d)) by ring, pow_mul k 2]
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem affineTests_upper {u : ℂ → Fin d → ℂ} (hu : AnalyticOnNhd ℂ u (closedBall 0 1)) :
    ∀ᶠ k : ℕ in atTop, ∀ p ∈ affineTests d k, ∀ z, ‖z‖ ≤ 1 → ‖eval (u z) p‖ ≤ (2 : ℝ)^(k^6) := by
  obtain ⟨R,hR⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨a,ha⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop d, eventually_ge_atTop 2]
    with k hk hd h₂ p hp z hz
  have hx : ‖u z‖ ≤ (↑(2*k) : ℝ) := (hR z (mem_closedBall_zero_iff.mpr hz)).trans
    (ha.le.trans (by exact_mod_cast show a ≤ 2*k by omega))
  refine (eval_bound (by omega) (by omega) (affineTests_subset _ _ hp) hx).trans ?_
  apply pow_le_pow_right₀ (by norm_num)
  rw [show k^6 = (k^2)^3 by ring]
  exact Nat.pow_le_pow_left (by nlinarith) _

end ZilberPink.Separation
