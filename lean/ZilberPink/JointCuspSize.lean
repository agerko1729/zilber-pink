import ZilberPink.JointCuspAction
import ZilberPink.JointDiskGrowth

/-! # A simultaneous polynomial bound on the translating matrices -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix NormedSpace HodgeMinors Filter
open scoped Matrix.Norms.Elementwise Topology

variable {r k : ℕ} {N : Fin k → Mat r}

private theorem mul_bound {A B : Mat r} {c b : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, ‖A i j‖ ≤ c) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j) : ‖(A * B) i j‖ ≤ r * (c * b) := by
  rw [mul_apply]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin r, c * b := Finset.sum_le_sum fun l _ => by
      rw [norm_mul]
      exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) hc
    _ = _ := by simp

theorem action_bound (h : ∀ i j, Commute (N i) (N j)) (hn : ∀ i, IsNilpotent (N i)) (A : Mat r) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ z : Vec k, (∀ i, 1 ≤ ‖z i‖) →
      ∀ i j, ‖(action N z * A) i j‖ ≤ C * (1+‖z‖)^n := by
  have hs (S : Finset (Fin k)) :
      ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ z : Vec k, (∀ i, 1 ≤ ‖z i‖) →
        ∀ i j, ‖(exp (∑ l ∈ S, z l • N l) * A) i j‖ ≤ C * (1+‖z‖)^n := by
    induction S using Finset.induction with
    | empty =>
      refine ⟨‖A‖,0,norm_nonneg _,fun _ _ i j => ?_⟩
      simp only [Finset.sum_empty,exp_zero,one_mul,pow_zero,mul_one]
      exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
    | @insert i S hi ih =>
      obtain ⟨C,n,hC,ha⟩ := ih
      obtain ⟨B,m,hb⟩ := (LogPolynomial.Frame.exp_nilpotent (hn i)).polynomial_bound
      refine ⟨r * (B:ℝ) * C,m+n,by positivity,fun z hz u v => ?_⟩
      rw [action_insert h hi,mul_assoc]
      have hh (u v) : ‖phase (N i) (z i) u v‖ ≤ (B:ℝ) * (1+‖z‖)^m := by
        refine (hb.self_of_nhds (z i) (hz i) u v).trans ?_
        gcongr
        exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_left zero_le_one)
      refine (mul_bound (by positivity) hh (ha z hz) u v).trans_eq ?_
      rw [pow_add]
      ring
  exact hs Finset.univ

end ZilberPink.Coordinates.JointCusp
