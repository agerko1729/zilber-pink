import ZilberPink.ABFOrder

/-!
# Cancellation in the estimate of mean jet order

Record the scalar bounds that would be needed from the
measurements of OpenAI, *Effective Zilber–Pink for mixed
Shimura varieties*, in the discussion of short bands. The
construction of the measurements is a separate obligation.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

/-- The lower bound includes the original digit shift and the loss
on passing to the middle band. The logarithm of the lattice
index in normalized units is nonnegative. -/
structure BandBounds (q d w : ℕ) (C length : ℝ) where
  bands : ℕ
  endpoint : ℝ
  shift : ℝ
  indexTerm : ℝ
  nonneg : 0 ≤ indexTerm
  source : ℝ
  row : Fin q → Fin bands → ℝ
  evaluation : Fin q → Fin bands → ℝ
  target : Fin q → ℝ
  lower : 2 * (endpoint + shift) * q - 4 * C * d * q + 2 * length * w -
    2 * (shift * q - indexTerm) ≤ source
  separate : source ≤ ∑ i, ∑ j, row i j
  transport : ∀ i j, row i j ≤ evaluation i j
  grade : ∀ i, ∑ j, evaluation i j ≤ target i
  upper : ∀ i, target i ≤ 2 * endpoint + 4 * C * d

variable {q d w : ℕ} {C length : ℝ} (H : BandBounds q d w C length)

theorem BandBounds.weight_add_index :
    length * w + H.indexTerm ≤ 4 * C * d * q := by
  have hu : H.source ≤ q * (2 * H.endpoint + 4 * C * d) := calc
    _ ≤ ∑ i, ∑ j, H.row i j := H.separate
    _ ≤ ∑ i, ∑ j, H.evaluation i j := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => H.transport i j
    _ ≤ ∑ i, H.target i := Finset.sum_le_sum fun i _ => H.grade i
    _ ≤ ∑ _ : Fin q, (2 * H.endpoint + 4 * C * d) := Finset.sum_le_sum fun i _ => H.upper i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [H.lower,hu]

include H in
theorem BandBounds.weight_le (hl : 0 < length) : (w : ℝ) ≤ (4*C/length) * d * q := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith only [H.weight_add_index,H.nonneg]

end
end ZilberPink.Coordinates.Jets
