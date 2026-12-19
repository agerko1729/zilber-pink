import ZilberPink.StepFrameDenominator

/-!
# Clearing denominators for operators diagonal on Hodge summands
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

def numerator (s : ℤ → ℂ) : Mat r := fun i j => ∑ q ∈ Finset.univ.image a,
  s q * (projected a τ q L i j - projected a τ (q+1) L i j)

theorem numerator_eq (B : Mat r) (hτ : ∀ i, a (τ i) = w - a i) (hb : B.det ≠ 0)
    (hL : ∀ q, step a B q = step a L q) (hc : ∀ j, star (B.col j) ∈ step a L (w - a j))
    (s : ℤ → ℂ) :
    denominator a τ L ≠ 0 ∧ numerator a τ L s = denominator a τ L • op a B s := by
  have hg (p) := determinant_projector a τ p L B hτ hb hL hc
  have he (q : ℤ) (hq : q ∈ levels a) : projected a τ q L = denominator a τ L • projector a B q := by
    rw [projected_eq a τ q L hq (hg q).1,← (hg q).2]
  refine ⟨Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero 2 (hg p).1,?_⟩
  ext i j
  simp only [numerator,Matrix.smul_apply,smul_eq_mul,op_eq_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [he p (levels_mem a hp).1,he (p+1) (levels_mem a hp).2,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul]
  ring
end
end ZilberPink.Coordinates.JointCusp.StepFrame
