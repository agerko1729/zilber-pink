import ZilberPink.CornerStepPairs
import ZilberPink.StepFrameColumns

/-! # Factoring the moving columns through two fixed adapted blocks -/

namespace ZilberPink.Coordinates.JointCusp.Corner

open Module Matrix WeightEstimate
noncomputable section

variable {r : ℕ} {B : Mat r} {a : Fin r → ℤ} {p w : ℤ}
    (P : Pick a p B) (Q : Pick a (w+1-p) B) (τ : Equiv.Perm (Fin r)) (hτ : ∀ i, a (τ i) = w-a i)

def columns (M : Mat r) : Mat r := fun i j =>
  if p ≤ a j then M.mulVec (P.c (P.e j)) i else star (M.mulVec (Q.c (Q.e (τ j))) i)

private theorem Pick.expand_apply (M : Mat r) {j : Fin r} (hj : p ≤ a j) (i : Fin r) :
    ∑ t, M.mulVec (P.c (P.e t)) i * (if p ≤ a t then P.c.coord (P.e t) (B.col j) else 0) = (M*B) i j := by
  have he := congrArg (fun v => M.mulVec v i) (P.expand hj)
  simp only [mulVec_sum,Finset.sum_apply,mulVec_smul,Pi.smul_apply,smul_eq_mul] at he
  exact (Finset.sum_congr rfl fun _ _ => mul_comm ..).trans he

include hτ in
theorem columns_mixed (M : Mat r) :
    columns P Q τ M * mixed P Q τ B = StepFrame.matrix a τ p (M*B) := by
  ext i j
  rw [Matrix.mul_apply,StepFrame.matrix]
  by_cases hj : p ≤ a j
  · rw [if_pos hj,← P.expand_apply M hj i]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : p ≤ a t <;> simp [columns,mixed,ht,hj]
  have he := Q.expand_apply M (j := τ j) (by rw [hτ];omega) i
  have hh := (Equiv.sum_comp τ (fun t => M.mulVec (Q.c (Q.e t)) i *
    (if w+1-p ≤ a t then Q.c.coord (Q.e t) (B.col (τ j)) else 0))).trans he
  rw [if_neg hj,← hh,star_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hu : w+1-p ≤ a (τ t) ↔ ¬p ≤ a t := by rw [hτ];omega
  by_cases ht : p ≤ a t <;> simp [columns,mixed,ht,hj,hu,star_mul']

theorem continuous_mixed : Continuous (mixed P Q τ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hs (b : Basis (Fin r) ℂ (Vec r)) (m n : Fin r) : Continuous (fun L : Mat r => b.coord m (L.col n)) :=
    (b.coord m).continuous_of_finiteDimensional.comp (continuous_pi fun k => (continuous_apply n).comp (continuous_apply k))
  unfold mixed
  by_cases hi : p ≤ a i <;> by_cases hj : p ≤ a j <;> simp only [hi,hj,if_true,if_false]
  · exact hs _ _ _
  · exact continuous_const
  · exact continuous_const
  exact continuous_star.comp (hs ..)

end
end ZilberPink.Coordinates.JointCusp.Corner
