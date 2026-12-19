import ZilberPink.QPHolomorphic
import Mathlib.Analysis.Complex.Liouville

/-!
# From a Taylor coefficient to simultaneous separation

The order of the coefficient and its negative base-two
logarithm have a common bound. Cauchy's inequality supplies
a point of the inner disk with a corresponding lower bound.
-/

namespace ZilberPink.Separation

open Filter Metric

def JetBound (f : ℂ → ℂ) (B : ℕ) : Prop :=
  ∃ n ≤ B, n.factorial * (2 : ℝ)⁻¹ ^ B ≤ ‖iteratedDeriv n f 0‖

theorem JetBound.exists_value {f : ℂ → ℂ} {B : ℕ} (h : JetBound f B)
    (hf : DifferentiableOn ℂ f (closedBall 0 1)) :
    ∃ z, ‖z‖ ≤ 1 / 32 ∧ (2 : ℝ)⁻¹ ^ (6*B+1) ≤ ‖f z‖ := by
  obtain ⟨n,hn,hl⟩ := h
  by_contra! he
  have hh : ‖iteratedDeriv n f 0‖ ≤ n.factorial * (2 : ℝ)⁻¹ ^ (6*B+1) / (1/32)^n := by
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num)
      (hf.diffContOnCl_ball (closedBall_subset_closedBall (by norm_num))) ?_
    exact fun z hz => (he z (mem_sphere_zero_iff_norm.mp hz).le).le
  have ht := (le_div_iff₀ (by positivity)).mp (hl.trans hh)
  rw [mul_assoc] at ht
  have hu := le_of_mul_le_mul_left ht (by positivity)
  rw [show (1 / 32 : ℝ) = (2 : ℝ)⁻¹ ^ 5 by norm_num, ← pow_mul, ← pow_add] at hu
  have hv : (2 : ℝ)⁻¹ ^ (6*B) ≤ (2 : ℝ)⁻¹ ^ (B + 5*n) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ] at hu
  linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (6*B)]

theorem DiskBounds.of_jet {f : ℂ → ℂ} {A B : ℕ} (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hu : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ (2 : ℝ)^A) (hj : JetBound f B) (hb : 6*B+1 ≤ A) :
    DiskBounds f A := by
  obtain ⟨z,hz,hl⟩ := hj.exists_value hf
  exact ⟨hf,hu,z,hz,(pow_le_pow_of_le_one (by norm_num) (by norm_num) hb).trans hl⟩

end ZilberPink.Separation
