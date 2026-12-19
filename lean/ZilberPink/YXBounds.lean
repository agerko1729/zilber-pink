import ZilberPink.YXStrip
import ZilberPink.YDRotation

/-!
# Quantitative margins in rotated coordinates
-/

namespace ZilberPink.Energy.Cut

open Set

variable (P : Finset ℂ) (p : ℂ) (R ε : ℝ)

structure Bounds (A : Axis) : Prop where
  nonempty : P.Nonempty
  pos : 0 < ε
  base : ‖p‖ ≤ R
  size : ∀ q ∈ P, ‖q‖ + ε ≤ R
  apart : ∀ q ∈ P, ε ≤ |A.x p - A.x q|
  gaps : ∀ q ∈ P, ∀ t ∈ P, q ≠ t → 2 * ε ≤ |A.x q - A.x t|

namespace Bounds

variable {P p R ε} {A : Axis} (h : Bounds P p R ε A)

include h

theorem radius_pos : 0 < R := by
  obtain ⟨q, hq⟩ := h.nonempty
  exact (add_pos_of_nonneg_of_pos (norm_nonneg _) h.pos).trans_le (h.size q hq)

theorem injective : InjOn A.x (P : Set ℂ) := by
  intro q hq t ht he
  by_contra hn
  have hh := h.gaps q hq t ht hn
  rw [he, sub_self, abs_zero] at hh
  linarith only [hh, h.pos]

theorem regular : p ∈ A.safe P 1 ∩ A.safe P (-1) :=
  (A.regular_iff P p).mpr fun q hq => sub_ne_zero.mp (abs_pos.mp (h.pos.trans_le (h.apart q hq)))

theorem sample {v : ℝ} (hv : v ∈ A.samples P ε) : |v| ≤ R := by
  rcases Finset.mem_union.mp hv with hs | hs
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    exact (abs_sub _ _).trans ((add_le_add (A.abs_x q) (abs_of_pos h.pos).le).trans (h.size q hq))
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
  exact (abs_add_le _ _).trans ((add_le_add (A.abs_x q) (abs_of_pos h.pos).le).trans (h.size q hq))

theorem gap_above (q : ℂ) (hq : q ∈ P) : ε ≤ R - A.y q := by
  linarith only [h.size q hq, A.abs_y q, le_abs_self (A.y q)]

theorem gap_below (q : ℂ) (hq : q ∈ P) : ε ≤ A.y q + R := by
  linarith only [h.size q hq, A.abs_y q, neg_le_abs (A.y q)]

theorem above (q : ℂ) (hq : q ∈ P) : 1 * A.y q < 1 * R := by
  linarith only [h.gap_above q hq, h.pos]

theorem below (q : ℂ) (hq : q ∈ P) : -1 * A.y q < -1 * (-R) := by
  linarith only [h.gap_below q hq, h.pos]

end Bounds
end ZilberPink.Energy.Cut
