import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field

/-!
# Entropy of a finite reading on a nonempty cell

Weights here are uniform on the input labels. The entropy
uses natural logarithms. Its upper bound uses only the
number of possible outputs.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

variable {X Y : Type}

theorem entropy_le_log {S : Finset X} {p : X → ℝ} (hp : ∀ x ∈ S, 0 ≤ p x)
    (hm : ∑ x ∈ S, p x = 1) {k : ℕ} (hk : 0 < k) (hs : S.card ≤ k) :
    ∑ x ∈ S, Real.negMulLog (p x) ≤ Real.log k := by
  have ht : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hw : ∑ x ∈ S, Real.negMulLog (p x * k) ≤ ∑ x ∈ S, (1 - p x * k) :=
    Finset.sum_le_sum fun x hx => Real.negMulLog_le_one_sub_self (mul_nonneg (hp x hx) ht.le)
  simp only [Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    hm,one_mul,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hw
  rw [show Real.negMulLog (k:ℝ) = -(k:ℝ) * Real.log k from rfl] at hw
  exact (mul_le_mul_iff_right₀ ht).mp (by linarith [show (S.card:ℝ) ≤ k from Nat.cast_le.mpr hs])

variable [DecidableEq Y] (U : Finset X) (r : X → Y)

def probability (y : Y) : ℝ := ((U.filter fun x => r x = y).card : ℝ) / U.card

def entropy : ℝ := ∑ y ∈ U.image r, Real.negMulLog (probability U r y)

theorem probability_nonneg (y : Y) : 0 ≤ probability U r y := by
  unfold probability
  positivity

theorem probability_le_one (hu : U.Nonempty) (y : Y) : probability U r y ≤ 1 := by
  rw [probability,div_le_one (Nat.cast_pos.mpr hu.card_pos)]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

theorem probability_sum (hu : U.Nonempty) : ∑ y ∈ U.image r, probability U r y = 1 := by
  simp only [probability,← Finset.sum_div,← Nat.cast_sum,← Finset.card_eq_sum_card_image]
  exact div_self (Nat.cast_ne_zero.mpr hu.card_pos.ne')

theorem entropy_nonneg (hu : U.Nonempty) : 0 ≤ entropy U r :=
  Finset.sum_nonneg fun y _ => Real.negMulLog_nonneg (probability_nonneg U r y) (probability_le_one U r hu y)

theorem entropy_bound (hu : U.Nonempty) {k : ℕ} (hk : (U.image r).card ≤ k) :
    entropy U r ≤ Real.log k :=
  entropy_le_log (fun y _ => probability_nonneg U r y) (probability_sum U r hu)
    ((hu.image r).card_pos.trans_le hk) hk

end

end ZilberPink.DyadicOrbit.Readings
