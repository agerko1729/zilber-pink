import ZilberPink.GramLeakBlocks
import ZilberPink.GramLeakBound

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open CauchyJet FrameTaylor Matrix
open scoped Matrix.Norms.L2Operator
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {d l : ℕ}

omit [DecidableEq I] in
theorem entry_bound (T : Matrix I J ℂ) (i : I) (j : J) : ‖T i j‖ ≤ ‖T‖ := by
  let v : EuclideanSpace ℂ J := PiLp.single 2 j (1:ℂ)
  have h : ‖eu (T.mulVec v.ofLp)‖ ≤ ‖T‖ * ‖v‖ := T.l2_opNorm_mulVec v
  have he : (T.mulVec v.ofLp) i = T i j := by
    change (T.mulVec (Pi.single j 1)) i = _
    rw [mulVec_single_one]
    rfl
  rw [← he]
  refine (PiLp.norm_apply_le (eu (T.mulVec v.ofLp)) i).trans ?_
  simpa only [v,PiLp.norm_single,norm_one,mul_one] using h

theorem norm_blocks {T : Matrix (Modes I d) (Modes I l) ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hT : ∀ a b, ‖block T a b‖ ≤ B) : ‖T‖ ≤ (2:ℝ)^(d+l)*B := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  let w := T.mulVec v.ofLp
  have he (a : Fin d) : row w a = ∑ j, eu ((block T a j).mulVec (row v.ofLp j).ofLp) := by
    ext x
    change w (a,x) = (EuclideanSpace.proj x : EuclideanSpace ℂ I →L[ℂ] ℂ) _
    rw [map_sum]
    exact Fintype.sum_prod_type _
  have hl : (l:ℝ) ≤ 2^l := by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
  have hr (a : Fin d) : ‖row w a‖ ≤ (2:ℝ)^l * (B*‖v‖) := by
    rw [he]
    calc
      _ ≤ ∑ j, ‖eu ((block T a j).mulVec (row v.ofLp j).ofLp)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin l, B * ‖v‖ := Finset.sum_le_sum fun j _ =>
        ((block T a j).l2_opNorm_mulVec _).trans
          (mul_le_mul (hT a j) (row_le v.ofLp j) (norm_nonneg _) hB)
      _ = (l:ℝ)*(B*‖v‖) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
  change ‖eu w‖ ≤ _
  exact (norm_of_rows w (by positivity) hr).trans_eq (by rw [pow_add];ring)

end
end ZilberPink.GramLeak
