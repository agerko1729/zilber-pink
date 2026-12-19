import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-!
# Local quadratic support for a bounded increasing function

The exponent is chosen so the quadratic loss can be absorbed
by the polarization estimate.
-/

namespace ZilberPink.Coordinates.FixedPart

open Filter
open scoped Topology

noncomputable def boundedPower (e x : ℝ) : ℝ := -(x ^ (-e))

theorem quadratic_support {e y : ℝ} (he : 0 < e) (hy : 0 < y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 y,
      boundedPower e y + c * (4 * y * (x - y) - 2 * (1 + 2 * e) * (x - y)^2) ≤ boundedPower e x := by
  let d := e * y ^ (-e - 1)
  let c := d / (4 * y)
  have hd : 0 < d := mul_pos he (Real.rpow_pos_of_pos hy _)
  have hc : 0 < c := div_pos hd (by linarith)
  have hc' : c * (4 * y) = d := div_mul_cancel₀ _ (by linarith)
  let f := fun x : ℝ => boundedPower e x - c * (4 * y * (x - y) - 2 * (1 + 2 * e) * (x - y)^2)
  let g := fun x : ℝ => e * x ^ (-e - 1) - c * (4 * y - 4 * (1 + 2 * e) * (x - y))
  have hf (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have ht := (hasDerivAt_id' x).sub_const y
    have hu := ((ht.const_mul (4 * y)).sub ((ht.pow 2).const_mul (2 * (1 + 2 * e)))).const_mul c
    have hw := (Real.hasDerivAt_rpow_const (p := -e) (Or.inl hx.ne')).neg.sub hu
    convert hw using 1
    dsimp [g]
    ring
  have hk : deriv f y = 0 := by
    rw [(hf y hy).deriv]
    simp only [g, sub_self, mul_zero, sub_zero, hc', d]
  have hh : deriv f =ᶠ[𝓝 y] g := (eventually_gt_nhds hy).mono fun x hx => (hf x hx).deriv
  have hm : HasDerivAt g (e * ((-e - 1) * y ^ (-e - 1 - 1)) + c * (4 * (1 + 2 * e))) y := by
    have ht := (((hasDerivAt_id' y).sub_const y).const_mul (4 * (1 + 2 * e))).const_sub (4 * y)
    have hw := ((Real.hasDerivAt_rpow_const (p := -e - 1) (Or.inl hy.ne')).const_mul e).sub (ht.const_mul c)
    convert hw using 1
    ring
  have hl : 0 < deriv (deriv f) y := by
    rw [hh.deriv_eq, hm.deriv, Real.rpow_sub hy, Real.rpow_one]
    apply pos_of_mul_pos_left _ hy.le
    have h : e * ((-e - 1) * (y ^ (-e - 1) / y)) * y = (-e - 1) * d := by
      rw [mul_assoc, mul_assoc, div_mul_cancel₀ _ hy.ne']
      dsimp [d]
      ring
    rw [add_mul, h, show c * (4 * (1 + 2 * e)) * y = c * (4 * y) * (1 + 2 * e) by ring, hc']
    nlinarith only [mul_pos he hd]
  refine ⟨c, hc, ?_⟩
  filter_upwards [isLocalMin_of_deriv_deriv_pos hl hk (hf y hy).continuousAt] with x hx
  simp only [f, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] at hx
  exact le_sub_iff_add_le.mp hx

end ZilberPink.Coordinates.FixedPart
