import ZilberPink.EADerivative
import ZilberPink.ENHorizontal
import ZilberPink.MTFiltration

/-!
# Testing the filtration by the commutator representation

A negative entry of a matrix is detected by bracketing it
with a diagonal matrix unit. This proves that the differential
reflects the parabolic, even though it kills the scalars.
-/

namespace ZilberPink.Coordinates.EndHodge

open Segre

variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r}

theorem ad_in_frame (hB : B.det ≠ 0) (X : Mat r) :
    sandwich (action B)⁻¹ (action B) (ad X) = ad (sandwich B⁻¹ B X) := by
  have hu := isUnit_iff_ne_zero.mpr hB
  rw [← action_inv hB]
  change pair B⁻¹ B⁻¹⁻¹ * (pair X 1 - pair 1 X) * pair B B⁻¹ =
    pair (B⁻¹ * X * B) 1 - pair 1 (B⁻¹ * X * B)
  rw [Matrix.nonsing_inv_nonsing_inv B hu, mul_sub, sub_mul]
  simp only [pair_mul, mul_one, one_mul, B.nonsing_inv_mul hu, mul_assoc]

theorem ad_mem_endFiltration_iff (hB : B.det ≠ 0) (m : ℤ) (hm : m ≤ 0) (X : Mat r) :
    ad X ∈ endFiltration (label a) (action B) m ↔ X ∈ endFiltration a B m := by
  rw [mem_endFiltration_iff (action_det_ne hB), mem_endFiltration_iff hB, ad_in_frame hB]
  exact ad_lower_iff a (sandwich B⁻¹ B X) m hm

theorem ad_mem_parabolic_iff (hB : B.det ≠ 0) (X : Mat r) :
    ad X ∈ parabolic (label a) (action B) ↔ X ∈ parabolic a B := by
  simpa only [endFiltration_zero] using ad_mem_endFiltration_iff (a := a) hB 0 le_rfl X

end ZilberPink.Coordinates.EndHodge
