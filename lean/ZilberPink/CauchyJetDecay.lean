import ZilberPink.CauchyJetEstimate

namespace ZilberPink.CauchyJet

open Set Function Filter
open scoped Topology
noncomputable section


open Metric

open FrameTaylor
open scoped Matrix.Norms.L2Operator

/-- Choose the ratio of the two jet lengths using only the bounds
on disk radii. -/
theorem exists_length (R : ℝ) : ∃ n : ℕ, 0 < n ∧ (2*R)^4*(1/2:ℝ)^n ≤ 1/2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(2*R)^4)
  have hp : 0 < n := by exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ 2*(2*R)^4) hn
  refine ⟨n,hp,?_⟩
  have h : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

variable {I : Type} [Fintype I] [DecidableEq I] {p q : ℂ}
    {A B : ℂ → Matrix I I ℂ} {r M R : ℝ}

/-- Euclidean operator norm on the product of mode and register
indices. Neither the length choice nor the prefactor includes the
dimension of the register. -/
theorem Patch.decay (H : Patch p q A B r M) (hR : 1 ≤ R) (hr : 2*r ≤ R) (hu : (r/4)⁻¹ ≤ R)
    {n : ℕ} (hn : (2*R)^4*(1/2:ℝ)^n ≤ 1/2) (d : ℕ) :
    ‖transport p q (jets A) (jets B) d (n*d) - 1‖ ≤ 2*M^2*(1/2:ℝ)^d := by
  let T := transport p q (jets A) (jets B) d (n*d)
  have hm : 2*M^2*(2*R)^(4*d)*(1/2:ℝ)^(n*d) ≤ 2*M^2*(1/2:ℝ)^d := by
    rw [pow_mul,pow_mul,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (by positivity)
  change ‖T - 1‖ ≤ _
  rw [norm_sub_rev,Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖eu ((1-T).mulVec v.ofLp)‖ ≤ _
  rw [Matrix.sub_mulVec,Matrix.one_mulVec]
  exact (H.norm_error hR hr hu v.ofLp (n*d)).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg v))

end
end ZilberPink.CauchyJet
