import ZilberPink.FAEnergy

/-!
# Energies of a filtration step and its graded piece

Opposition identifies conjugate components. The sign change
between adjacent steps recovers the nonnegative energy of
a component from the signed projection energies.
-/

namespace ZilberPink.Coordinates.FixedPart

open Matrix SplitAnalytic FiniteMonodromy

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {v : Vec r}

theorem energy_nonneg (hB : Polarized w a Q B) (hv : v ∈ piece a B p) : 0 ≤ energy w p Q v := by
  by_cases h : v = 0
  · simp [h]
  exact (hB.positive _ _ hv h).le

theorem energy_neg_pred (w p : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (v : Vec r) :
    energy w p Q v = -energy w (p - 1) Q v := by
  unfold energy
  rw [show 2 * p - w = 2 + (2 * (p - 1) - w) by omega, zpow_add₀ Complex.I_ne_zero,
    zpow_two, Complex.I_mul_I, neg_one_mul, neg_mul, Complex.neg_re]

theorem energy_star (w p : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (v : Vec r) :
    energy w (w - p) Q (star v) = energy w p Q v := by
  have hi : star Complex.I = Complex.I⁻¹ := by simp
  have he : star (Complex.I ^ (2 * p - w) * pairing Q v (star v)) =
      Complex.I ^ (2 * (w - p) - w) * pairing Q (star v) (star (star v)) := by
    rw [star_mul', star_zpow₀, hi, _root_.inv_zpow, ← _root_.zpow_neg,
      show -(2 * p - w) = 2 * (w - p) - w by omega]
    simp only [pairing, star_sum, star_mul', star_ratCast, Pi.star_apply]
  unfold energy
  rw [← he, Complex.star_def, Complex.conj_re]

theorem star_hodgeComponent (hB : Polarized w a Q B) (v : Vec r) (p : ℤ) :
    star (hodgeComponent a B v p) = hodgeComponent a B (star v) (w - p) := by
  have h := projection_complement hB (w - p) (star v)
  have k := projection_complement hB (w - p + 1) (star v)
  rw [show w + 1 - (w - p) = p + 1 by omega, star_star] at h
  rw [show w + 1 - (w - p + 1) = p by omega, star_star] at k
  rw [component_eq, component_eq, star_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans (k.trans h.symm))

theorem energy_component (hB : Polarized w a Q B) (v : Vec r) (p : ℤ) :
    energy w p Q (hodgeComponent a B v p) =
      energy w p Q ((projector a B p).mulVec v) + energy w (p + 1) Q ((projector a B (p + 1)).mulVec v) := by
  have he := energy_add hB (hodgeComponent_mem a B v p) (u := (projector a B (p + 1)).mulVec v)
    (fun j hj => (mem_columns hB.basis _ _).mp (projection_mem a B (p + 1) v) j
      (by change ¬ p + 1 ≤ a j; omega))
  have hc : hodgeComponent a B v p + (projector a B (p + 1)).mulVec v = (projector a B p).mulVec v :=
    (eq_sub_iff_add_eq.mp (component_eq a B v p))
  rw [hc] at he
  rw [energy_neg_pred w (p + 1), add_sub_cancel_right, he]
  abel

end ZilberPink.Coordinates.FixedPart
