import ZilberPink.CollisionChart
import ZilberPink.ACHModerate

/-! # A logarithmic inverse bound prevents power decay -/

namespace ZilberPink.Coordinates.WeightedDisk

open Filter
open scoped Topology

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Nonempty I]
    {v : E → I → ℂ} {D : E → ℝ} {b : E} {z : ℂ → ℂ}

theorem slow_of_log_bound (n : ℕ) (h : LogPolynomial.Growth (𝓝[≠] (0:ℂ)) id z)
    {C : ℝ} {m : ℕ} (hb : ∀ᶠ t in 𝓝[≠] (0:ℂ), 0 < D (t • b) ∧
      D (t • b) ≤ C * ‖z t‖ ^ m * ‖v (t • b)‖ ^ 2) : Slow v D b n := by
  classical
  have hu : ∃ᶠ t in 𝓝[≠] (0:ℂ), ∃ i, ‖v (t • b)‖ ≤ ‖v (t • b) i‖ := by
    apply Eventually.frequently
    refine Eventually.of_forall fun t => ?_
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => ‖v (t • b) i‖) Finset.univ_nonempty
    exact ⟨i,(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ _)⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp hu
  refine ⟨i,fun K => ?_⟩
  have ht := (h.small (m*(n+1))).norm.const_mul (K * |C|^(n+1))
  simp only [norm_zero,mul_zero,id_eq,norm_mul,norm_pow] at ht
  refine (hi.and_eventually (hb.and (ht.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))))).mono ?_
  rintro t ⟨ht,⟨hp,hu⟩,hh⟩
  let L := |C| * ‖z t‖^m
  have hL : 0 ≤ L := by unfold L;positivity
  have h₁ : D (t • b) ≤ L * ‖v (t • b) i‖^2 :=
    hu.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) ht _) (sq_nonneg _) hL)
  have h₂ : 1 ≤ L * (‖v (t • b) i‖^2 / D (t • b)) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,one_mul]
    exact h₁
  have h₃ : L^(n+1) * (K*‖t‖) < 1 := by
    unfold L
    rw [mul_pow,← pow_mul]
    convert hh using 1
    ring
  have h₄ := one_le_pow₀ (n := n+1) h₂
  rw [mul_pow] at h₄
  exact lt_of_mul_lt_mul_left (h₃.trans_le h₄) (pow_nonneg hL _)

end ZilberPink.Coordinates.WeightedDisk
