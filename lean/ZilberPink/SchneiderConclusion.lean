import ZilberPink.SchneiderEstimate
import ZilberPink.SchneiderScaled
import ZilberPink.SchneiderReduction

/-!
# Schneider separation and finiteness on the Legendre square
-/

namespace ZilberPink

open Filter Set RatioLog Coordinates
noncomputable section

namespace Schneider

variable {τ : ℂ} (hτ : 0 < τ.im) (ha : IsAlgebraic ℚ (Legendre.Delta.J τ+768))
  (hn : ¬UpperCharts.QuadraticSlope τ)

include hτ ha hn

/-- For each fixed degree bound the separation holds for all sufficiently
large height parameters. -/
theorem separation (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℂ, Bounded β d m → (b (m^72))⁻¹ < ‖β-τ‖ := by
  obtain ⟨L,w,h₁,h₂,hw,hg,hg'⟩ := Schneider.exists_scaled τ hτ ha
  let D : Curve := ⟨L,w,h₁,h₂.symm ▸ hτ,h₂.symm ▸ hn,hw,hg,hg'⟩
  rw [← (show D.tau = τ from h₂)]
  exact D.separation d

theorem transcendental : Transcendental ℚ τ := by
  intro h
  obtain ⟨d,m,hm⟩ := exists_bounded h
  obtain ⟨n,hN,hn'⟩ := ((separation hτ ha hn d).and (eventually_ge_atTop m)).exists
  have hh := hN τ (hm.mono le_rfl hn')
  rw [sub_self,norm_zero] at hh
  exact (inv_pos.mpr (b_pos _)).not_gt hh

theorem degreeGap (d : ℕ) : DegreeGap τ d := by
  refine ⟨72,?_⟩
  filter_upwards [separation hτ ha hn d] with m hm β _ hb
  exact (hm β hb).le

omit hτ ha hn

theorem ellipticEstimate : EllipticEstimate := fun _ hτ ha hn => degreeGap hτ ha hn 2

end Schneider

namespace Legendre.PeriodSquare

theorem arithmeticCurves : ArithmeticCurves :=
  arithmeticCurves_of_nonCMSeparation Schneider.ellipticEstimate.nonCMSeparation

/-- No condition on the field of definition of the curve is needed. -/
theorem finite_simultaneous {C : Subvariety Plane} (hd : sdim C ≤ 1) (ha : pair.data.a C = 2) :
    ((C : Set Plane) ∩ simultaneous).Finite := arithmeticCurves.finite hd ha

theorem finiteOptima : pair.FiniteOptima := arithmeticCurves_iff_finiteOptima.mp arithmeticCurves

theorem zilberPink : Variation.PullbackZilberPink (A:=plane) pair :=
  arithmeticCurves_iff_pullbacks.mp arithmeticCurves

end Legendre.PeriodSquare
end
end ZilberPink
