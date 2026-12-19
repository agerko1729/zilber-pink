import ZilberPink.YHNorm
import ZilberPink.YHAverage

/-!
# Disk energy in the metric on positive definite Hermitian forms
-/

namespace ZilberPink.Energy.Hermitian

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {r : ℕ} {H : ℂ → Mat r} {z : ℂ}

theorem density_continuous (hh : (H z).PosDef) (ha : ContDiffAt ℝ 1 H z) :
    ContinuousAt (density H) z := by
  have hi : ContinuousAt Inv.inv (H z) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp hh.isUnit).ne_zero
  have hx := hi.comp ha.continuousAt
  have hf := ha.continuousAt_fderiv one_ne_zero
  have hg (u : ℂ) : ContinuousAt (fun t => cartanSq (H t) (fderiv ℝ H t u)) z := by
    let F := fun x : Mat r × (ℂ →L[ℝ] Mat r) => (x.1 * x.2 u * x.1 * (x.2 u)ᴴ).trace.re
    have hc : Continuous F := by unfold F; fun_prop
    let g := fun t => ((H t)⁻¹, fderiv ℝ H t)
    have hh' : ContinuousAt g z := hx.prodMk hf
    have hfg : ContinuousAt (F ∘ g) z := hc.continuousAt.comp hh'
    exact hfg
  exact (hg 1).add (hg Complex.I)

namespace Chart

variable (P : Chart r)

noncomputable def energy : ℝ := ∫ z in P.disk.region, density P.H z

theorem energy_nonneg : 0 ≤ P.energy :=
  setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun z hz => density_nonneg (P.pos z hz)

theorem dispersion {v : Vec r} (hv : v ≠ 0) :
    (∫ z, |logNorm (P.H z) v - P.mean v| ∂P.disk.prob) ≤ 8 * Real.sqrt P.energy := by
  have hh := P.disk.poincare_of_bound
    (fun z hz => (logNorm_smooth (P.smooth z hz) (P.pos z hz) hv).differentiableAt one_ne_zero)
    (fun z hz => (density_continuous (P.pos z hz) (P.smooth z hz)).sqrt.continuousWithinAt)
    (fun z hz => logNorm_gradient ((P.smooth z hz).differentiableAt one_ne_zero) (P.pos z hz) hv)
  have he : (∫ z in P.disk.region, Real.sqrt (density P.H z) ^ 2) = P.energy :=
    setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun z hz =>
      Real.sq_sqrt (density_nonneg (P.pos z hz))
  rwa [he] at hh

end Chart
end ZilberPink.Energy.Hermitian
