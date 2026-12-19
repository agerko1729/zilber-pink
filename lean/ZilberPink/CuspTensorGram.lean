import ZilberPink.YHCartan
import ZilberPink.ACQBounds

/-! # Comparing Gram matrices in orthonormal coordinates -/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Energy.Hermitian
open scoped ComplexOrder

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B C S : Mat r}

theorem exists_orthonormal (hB : Polarized w a Q B) :
    ∃ S : Mat r, IsUnit S.det ∧ Sᴴ * weilForm w a Q B * S = 1 := by
  obtain ⟨A,hA,he⟩ := exists_gram (weil_posDef hB)
  refine ⟨A⁻¹,?_,?_⟩
  · rw [det_nonsing_inv,Ring.inverse_eq_inv]
    exact hA.inv
  change weilForm w a Q B = Aᴴ * A at he
  rw [he,← mul_assoc,← conjTranspose_mul,mul_nonsing_inv _ hA,conjTranspose_one,one_mul,mul_nonsing_inv _ hA]

theorem sq_column (S : Mat r) (i : Fin r) :
    sq w a Q B (S.col i) = ((Sᴴ * weilForm w a Q B * S) i i).re := by
  change qForm (S.col i) _ = _
  rw [← mulVec_single_one,← qForm_change]
  change MetricCompact.quadratic _ _ = _
  simp only [MetricCompact.quadratic,Pi.star_single,star_one,mulVec_single_one,single_one_dotProduct,col_apply]

theorem compare_columns (hC : Polarized w a Q C) (hS : IsUnit S.det) (hB : Sᴴ * weilForm w a Q B * S = 1)
    {L : ℝ} (h : ∀ i, sq w a Q C (S.col i) ≤ L) (v : Vec r) :
    sq w a Q C v ≤ (2^r * L) * sq w a Q B v := by
  let u := S⁻¹.mulVec v
  have he : S.mulVec u = v := by rw [show u = _ from rfl,mulVec_mulVec,mul_nonsing_inv _ hS,one_mulVec]
  have ha : sq w a Q B v = ∑ i, ‖u i‖^2 := by
    rw [← he]
    change qForm (S.mulVec u) _ = _
    rw [← qForm_change,hB,qForm_one]
  have hb : ∑ i, u i • S.col i = v := by
    rw [← he]
    ext j
    simp [mulVec,dotProduct,mul_comm]
  have ht := WeightEstimate.sq_finite_sum hC (fun i => u i • S.col i) Finset.univ
  rw [hb,Finset.card_univ,Fintype.card_fin] at ht
  rw [ha,mul_assoc,Finset.mul_sum]
  refine ht.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
  rw [WeightEstimate.sq_smul,mul_comm L]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

end ZilberPink.Coordinates.DiskMetric
