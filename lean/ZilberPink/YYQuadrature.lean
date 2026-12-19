import ZilberPink.YYLaw

/-!
# A finite quadrature for the second moment

Summing the drops of the squared residual gives an explicit estimate
using both orientations at a finite mesh of thresholds.
-/

namespace ZilberPink.Transport.Law
open MeasureTheory
noncomputable section

private theorem residual_step (x z : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    2*d*residual (z+d) x ≤ residual z x ^ 2 - residual (z+d) x ^ 2 ∧
    residual z x ^ 2 - residual (z+d) x ^ 2 ≤ 2*d*residual (z+d) x + d^2 := by
  unfold residual
  by_cases h : 0 ≤ |x| - (z+d)
  · rw [max_eq_left h, max_eq_left (show 0 ≤ |x| - z by linarith)]
    constructor <;> nlinarith only [sq_nonneg d]
  · rw [max_eq_right (le_of_not_ge h)]
    have hl : 0 ≤ max (|x|-z) 0 := le_max_right _ _
    have hu : max (|x|-z) 0 ≤ d := max_le (by linarith) hd
    constructor
    · simp
    · simpa using pow_le_pow_left₀ hl hu 2

private def latticeSum (d : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  2 * d * ∑ j ∈ Finset.range n, residual (((j : ℝ)+1)*d) x

private theorem latticeSum_bounds {d : ℝ} (hd : 0 ≤ d) (n : ℕ) (x : ℝ) :
    latticeSum d n x ≤ x^2 - residual (n*d) x ^ 2 ∧
    x^2 - residual (n*d) x ^ 2 ≤ latticeSum d n x + n*d^2 := by
  induction n with
  | zero => simp [latticeSum, residual]
  | succ n ih =>
    have hs := residual_step x (n*d) hd
    have he : latticeSum d (n+1) x = latticeSum d n x + 2*d*residual (n*d+d) x := by
      unfold latticeSum
      rw [Finset.sum_range_succ, mul_add, add_mul, one_mul]
    rw [he, Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    constructor <;> linarith only [ih.1, ih.2, hs.1, hs.2]

def quadrature (P : Law) (d : ℝ) (n : ℕ) : ℝ :=
  2 * d * ∑ j ∈ Finset.range n, (P.test false (((j : ℝ)+1)*d) + P.test true (((j : ℝ)+1)*d))

theorem quadrature_bounds (P : Law) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    P.quadrature d n ≤ P.second ∧
    P.second ≤ P.quadrature d n + n*d^2 + P.quadraticTail (n*d) := by
  have hi (j : ℕ) : Integrable (residual (((j : ℝ)+1)*d)) P.μ :=
    P.residual_integrable (by positivity)
  have hs : Integrable (latticeSum d n) P.μ :=
    (integrable_finsetSum _ (fun j _ => hi j)).const_mul _
  have he : (∫ x, latticeSum d n x ∂P.μ) = P.quadrature d n := by
    unfold latticeSum quadrature
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j)]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => P.residual_integral_eq (by positivity))
  rw [← he]
  constructor
  · apply integral_mono hs P.sq_integrable
    exact fun x => (latticeSum_bounds hd n x).1.trans (sub_le_self _ (sq_nonneg _))
  · have hc : Integrable (fun _ : ℝ => n*d^2) P.μ := integrable_const _
    have h := integral_mono P.sq_integrable ((hs.add hc).add (P.tail_integrable (n*d)))
      (show ∀ x, x^2 ≤ latticeSum d n x + n*d^2 +
        (if n*d < |x| then x^2 else 0) from fun x => by
          have htail := residual_sq_le_tail (show 0 ≤ n*d by positivity) x
          linarith only [(latticeSum_bounds hd n x).2, htail])
    rw [integral_add' (hs.add hc) (P.tail_integrable _), integral_add' hs hc,
      integral_const, probReal_univ, one_smul] at h
    exact h

end
end ZilberPink.Transport.Law
