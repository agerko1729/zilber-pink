import ZilberPink.FlagRank
import Mathlib.Tactic.Linarith

/-!
# The precision needed in the two size comparisons

The auxiliary test measures the active fraction. After the
common terms cancel, the other test measures the active
fraction times the integer weight. Neither comparison is
established here for the arithmetic packets in §5.
-/

namespace ZilberPink.FlagRank

/-- The two tests may use varying fractions as the precision
increases. The lower bound must be independent of precision. -/
def SizeAgreement (a b : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ u v : ℝ,
    c ≤ u ∧ |u - v| ≤ ε ∧ |u * a - v * b| ≤ ε

theorem sizeAgreement_iff (a b : ℤ) : SizeAgreement a b ↔ a = b := by
  constructor
  · rintro ⟨c, hc, h⟩
    by_contra hn
    have hab : 1 ≤ |(a : ℝ) - b| := by
      have hd : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hn)
      have hh : (1 : ℤ) ≤ |a - b| := hd
      exact_mod_cast hh
    let d := 1 + |(b : ℝ)|
    have hd : 0 < d := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
    let ε := c / (2 * d)
    have hp : 0 < ε := div_pos hc (mul_pos zero_lt_two hd)
    obtain ⟨u, v, hu, he, hf⟩ := h ε hp
    have hk : ε * (2 * d) = c := div_mul_cancel₀ c (ne_of_gt (mul_pos zero_lt_two hd))
    have hs : c ≤ ε * d := calc
      c ≤ u := hu
      _ ≤ u * |(a : ℝ) - b| := le_mul_of_one_le_right (hc.le.trans hu) hab
      _ = |(u * a - v * b) - (u - v) * b| := by
        rw [show (u * a - v * b) - (u - v) * b = u * (a - b) by ring,
          abs_mul, abs_of_nonneg (hc.le.trans hu)]
      _ ≤ |u * a - v * b| + |(u - v) * b| := abs_sub _ _
      _ ≤ ε + ε * |(b : ℝ)| := by
        rw [abs_mul]
        exact add_le_add hf (mul_le_mul_of_nonneg_right he (abs_nonneg _))
      _ = ε * d := by dsimp [d]; ring
    linarith only [hk, hs, hc]
  rintro rfl
  exact ⟨1, zero_lt_one, fun ε h => ⟨1, 1, le_rfl, by simpa using h.le, by simpa using h.le⟩⟩

end ZilberPink.FlagRank
