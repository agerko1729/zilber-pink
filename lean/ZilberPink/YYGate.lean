import ZilberPink.YYDigits
import ZilberPink.YYUniform
import Mathlib.Data.Matrix.Mul

/-!
# The differing digit in a transposed level gate

On the dual labels the gate acts by right multiplication of row vectors.
A single matrix entry suffices for the Shannon bound regardless of the
other columns or their correlations with the pointed reading.
-/

namespace ZilberPink.Entropy
open Matrix
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t s : ℕ}

/-- Entropy of the transformed joint upper reading given the original reading. -/
def gateEntropy (A : Matrix ι ι (Label t s)) : ℝ :=
  uniformConditional (upperLabels (ι := ι) (t := t) (s := s))
    (fun x => upperLabels (x ᵥ* A))

theorem gate_reading (A : Matrix ι ι (Label t s)) (q m : ι) {c u : ℤ}
    (hA : A q m = (c : Label t s) + 2 ^ t * (u : Label t s)) (b : Background q t s) :
    ∃ (z : ℤ) (shift : ZMod (2 ^ s)), (0 ≤ z ∧ z < 2 ^ t) ∧
      ∀ j, upperLabels (labelsEquiv q t s (b,j) ᵥ* A) m = shift + reading s u c z j := by
  let n : ℤ := ((labelsEquiv q t s (b,0) ᵥ* A) m).val
  have hn : (n : Label t s) = (labelsEquiv q t s (b,0) ᵥ* A) m := by
    simp only [n, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨n % 2 ^ t, ((n / 2 ^ t : ℤ) : ZMod (2 ^ s)),
    ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩, ?_⟩
  intro j
  have h : (labelsEquiv q t s (b,j) ᵥ* A) m =
      ((n + (c + 2 ^ t * u) * (j.val : ℤ) : ℤ) : Label t s) := by
    rw [labelsEquiv_add q b j, add_vecMul, single_vecMul]
    change (labelsEquiv q t s (b,0) ᵥ* A) m + (j.val : Label t s) * A q m = _
    rw [hA, ← hn]
    push_cast
    ring
  change upper ((labelsEquiv q t s (b,j) ᵥ* A) m) = _
  rw [h, upper_intCast, reading_eq_upper_digits]
  have he : n + (c + 2 ^ t * u) * (j.val : ℤ) =
      (n % 2 ^ t + (c + 2 ^ t * u) * (j.val : ℤ)) + n / 2 ^ t * 2 ^ t := by
    linear_combination -Int.emod_add_mul_ediv n (2 ^ t)
  rw [he, Int.add_mul_ediv_right _ _ (by positivity), Int.cast_add, add_comm]

theorem gateEntropy_lower (A : Matrix ι ι (Label t s)) (q m : ι) {c u : ℤ}
    (hA : A q m = (c : Label t s) + 2 ^ t * (u : Label t s)) (hu : Odd u) (hst : s ≤ t) :
    (s : ℝ) * Real.log 2 - Real.log (|(c : ℝ)| + 2) ≤ gateEntropy A := by
  classical
  let L := labelsEquiv q t s
  let e := fun b => upperLabels (L (b,0))
  choose z shift hz hr using gate_reading A q m hA
  have hpos : (0 : ℝ) < Fintype.card (Background q t s) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [gateEntropy, uniformConditional_split L _ e (upperLabels_equiv q)]
  exact differing_digit_entropy _ _ hst hu (fun _ => (inv_pos.mpr hpos).le)
    (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne'])
    z hz _ (fun _ y => y m) shift hr

end
end ZilberPink.Entropy
