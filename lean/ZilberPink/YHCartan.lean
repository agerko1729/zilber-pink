import ZilberPink.YHFrobenius
import Mathlib.Analysis.Matrix.Order

/-!
# An invariant Hermitian metric on positive definite matrices

For a Hermitian tangent matrix A the squared norm is
the real trace of the square of H⁻¹ A. The adjoint
formula also works on arbitrary ambient matrices.
-/

namespace ZilberPink.Energy.Hermitian

open Matrix
open scoped ComplexOrder MatrixOrder

variable {r : ℕ}

noncomputable def cartanSq (H A : Mat r) : ℝ := (H⁻¹ * A * H⁻¹ * Aᴴ).trace.re

theorem cartanSq_hermitian (H A : Mat r) (h : A.IsHermitian) :
    cartanSq H A = ((H⁻¹ * A) ^ 2).trace.re := by rw [cartanSq, h.eq, pow_two, mul_assoc]

theorem frobeniusSq_trace (A : Mat r) : frobeniusSq A = (A * Aᴴ).trace.re := by
  change _ = (∑ i, ∑ j, A i j * star (A i j)).re
  simp only [frobeniusSq, Fintype.sum_prod_type, Complex.re_sum, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem exists_gram {H : Mat r} (hh : H.PosDef) : ∃ B : Mat r, IsUnit B.det ∧ H = Bᴴ * B := by
  obtain ⟨B, he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hh.posSemidef.nonneg
  rw [star_eq_conjTranspose] at he
  refine ⟨B, isUnit_iff_ne_zero.mpr fun hn => ?_, he⟩
  have hd := ((isUnit_iff_isUnit_det _).mp hh.isUnit).ne_zero
  exact hd (by rw [he, det_mul, hn, mul_zero])

theorem cartanSq_gram {B : Mat r} (hb : IsUnit B.det) (A : Mat r) :
    cartanSq (Bᴴ * B) A = frobeniusSq ((B⁻¹)ᴴ * A * B⁻¹) := by
  have he : (Bᴴ * B)⁻¹ = B⁻¹ * (B⁻¹)ᴴ := by
    apply Matrix.inv_eq_right_inv
    rw [mul_assoc, ← mul_assoc B, mul_nonsing_inv _ hb, one_mul, ← conjTranspose_mul,
      nonsing_inv_mul _ hb, conjTranspose_one]
  rw [cartanSq, he, frobeniusSq_trace, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [mul_assoc]
  rw [trace_mul_comm B⁻¹]
  simp only [mul_assoc]

theorem cartanSq_nonneg {H : Mat r} (hh : H.PosDef) (A : Mat r) : 0 ≤ cartanSq H A := by
  obtain ⟨B, hb, rfl⟩ := exists_gram hh
  rw [cartanSq_gram hb]
  exact frobeniusSq_nonneg _

theorem qForm_cartan_sq_le {H : Mat r} (hh : H.PosDef) (A : Mat r) (v : Vec r) :
    qForm v A ^ 2 ≤ cartanSq H A * qForm v H ^ 2 := by
  obtain ⟨B, hb, rfl⟩ := exists_gram hh
  rw [cartanSq_gram hb]
  exact qForm_normalized_sq_le hb A v

end ZilberPink.Energy.Hermitian
