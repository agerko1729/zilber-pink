import ZilberPink.SchneiderPropagation
import ZilberPink.SchneiderExtrapolation

/-!
# Approximation of nonquadratic period ratios of algebraic elliptic curves
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

namespace Curve

/-- The threshold can depend on the curve and on the degree bound. -/
theorem separation (D : Curve) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℂ, Bounded β d m → (b (m^72))⁻¹ < ‖β-D.tau‖ := by
  obtain ⟨u⟩ := D.exists_center
  obtain ⟨k,hk⟩ := u.fields d
  have hp : 0 < D.tau.im := D.positive
  filter_upwards [hk,eventually_scales k,power_large ‖D.w‖ 0,power_large D.tau.im⁻¹ 0,
    D.extrapolation u.regular] with m hfield h hw hp' hex β hb
  rw [pow_zero,mul_one] at hw hp'
  by_contra! herr
  have hβ : 0 < β.im := by
    have hm : m ≤ m^72 := by simpa only [pow_one] using h.inc (by decide : 1 ≤ 72)
    have hgap := (inv_lt_comm₀ (b_pos (m^72)) hp).mpr (hp'.trans_le (b_mono hm))
    have hy := (neg_le_abs (β-D.tau).im).trans (Complex.abs_im_le_norm (β-D.tau))
    rw [Complex.sub_im] at hy
    linarith only [herr,hgap,hy]
  obtain ⟨K,hK,F,hdeg,hF⟩ := hfield β hb
  letI := hK
  apply hF.no_propagation h hdeg hw.le hβ
  intro T c hT hT' hc hz r hr
  have R := h.room (h.pos hT) hT'
  have hs : m ≤ m^2 := by simpa only [pow_one] using h.inc (by decide : 1 ≤ 2)
  have he := hex _ _ _ _ T _ _ β c R hs h.card (h.allowance hT) herr hc hz r hr
  exact (mul_le_mul_of_nonneg_left he (b_pos _).le).trans_lt R.zero_error

end Curve
end
end ZilberPink.Schneider
