import ZilberPink.SchneiderMultiplicity
import ZilberPink.SchneiderIrrational
import ZilberPink.SchneiderGrid
import ZilberPink.CauchyJetTail

/-!
# A finite stopping order for the elliptic signal
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

theorem Curve.Center.nonzero_signal {D : Curve} (u : D.Center) {β : ℂ} (hβ : 0 < β.im)
    {L : ℕ} {c : Grid L → ℤ} (hc : c ≠ 0) :
    ∃ r ≤ (L+2)^6, CauchyJet.coefficient (D.signal u.z c β) r ≠ 0 := by
  have hn : β ≠ 0 := fun he => hβ.ne' (by rw [he,Complex.zero_im])
  have hd (γ : ℂ) (hγ : γ ≠ 0) : deriv (D.line u.z γ) 0 ≠ 0 := by
    rw [D.line_zero_deriv u.regular]
    exact mul_ne_zero u.hy (div_ne_zero hγ D.hw)
  have h₁ := D.regular_line u.regular 1
  have h₂ := D.regular_line u.regular β
  obtain ⟨r,hr,he⟩ := multiplicity_bound (D.equation 1) (D.equation β)
    (D.equation_degree _) (D.equation_degree _) (D.transverse hβ.ne')
    (D.line u.z 1) (D.line u.z β) (D.line_analytic h₁.self_of_nhds) (D.line_analytic h₂.self_of_nhds)
    (hd 1 one_ne_zero) (hd β hn) ((h₁.and h₂).mono fun z hz => ⟨D.line_sq hz.1,D.line_sq hz.2⟩)
    L (gridPoly c) (grid_nonzero c hc) (grid_degree c).1 (grid_degree c).2
  refine ⟨r,hr,?_⟩
  rw [CauchyJet.coefficient,smul_eq_mul,signal_grid]
  exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))) he

end
end ZilberPink.Schneider
