import ZilberPink.YHQuadratic
import Mathlib.Data.Real.Sqrt

/-!
# Frobenius control of the derivative of a quadratic form
-/

namespace ZilberPink.Energy.Hermitian

open Matrix MetricCompact

variable {r : ℕ}

noncomputable def frobeniusSq (A : Mat r) : ℝ := ∑ p : Fin r × Fin r, ‖A p.1 p.2‖ ^ 2

theorem frobeniusSq_nonneg (A : Mat r) : 0 ≤ frobeniusSq A := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem qForm_sq_le (A : Mat r) (v : Vec r) :
    qForm v A ^ 2 ≤ frobeniusSq A * qForm v 1 ^ 2 := by
  let f := fun p : Fin r × Fin r => ‖A p.1 p.2‖
  let g := fun p : Fin r × Fin r => ‖v p.1‖ * ‖v p.2‖
  let u := fun p : Fin r × Fin r => star (v p.1) * (A p.1 p.2 * v p.2)
  have he : star v ⬝ᵥ A.mulVec v = ∑ p, u p := by
    simp only [Fintype.sum_prod_type, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, u]
  have hv : (∑ p, g p ^ 2) = qForm v 1 ^ 2 := by
    rw [qForm_one, Fintype.sum_prod_type, pow_two (∑ i, ‖v i‖ ^ 2), Finset.sum_mul_sum]
    simp only [g, mul_pow]
  have hab : |qForm v A| ≤ ∑ p, f p * g p := calc
    |qForm v A| ≤ ‖star v ⬝ᵥ A.mulVec v‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ p, ‖u p‖ := by rw [he]; exact norm_sum_le _ _
    _ = ∑ p, f p * g p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [u, norm_mul, norm_star, f, g, mul_left_comm]
  rw [← hv, ← sq_abs (qForm v A)]
  exact (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)

theorem qForm_gram (B : Mat r) (v : Vec r) : qForm (B.mulVec v) 1 = qForm v (Bᴴ * B) := by
  rw [← qForm_change, mul_one]

theorem qForm_normalized_sq_le {B : Mat r} (hb : IsUnit B.det) (A : Mat r) (v : Vec r) :
    qForm v A ^ 2 ≤ frobeniusSq ((B⁻¹)ᴴ * A * B⁻¹) * qForm v (Bᴴ * B) ^ 2 := by
  have h := qForm_sq_le ((B⁻¹)ᴴ * A * B⁻¹) (B.mulVec v)
  rwa [qForm_gram, qForm_change, mulVec_mulVec, nonsing_inv_mul _ hb, one_mulVec] at h

end ZilberPink.Energy.Hermitian
