import ZilberPink.MotionNormalizedIntegral
import ZilberPink.MotionNormalizedReturns

/-!
# Disk omission for a variation under any complex affine change
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {Q P : Finset ℂ} {x y : punctured P}
    {V : Variation (model P) r} {A B : ℂ → Mat r}

open Energy.Characters LogDegree

namespace AffineSites

variable (e : AffineSites Q P)

theorem integral_pull (h : IntegralSpectra P A) : IntegralSpectra Q (e.pull A) := by
  intro σ y
  rw [e.pull_conjugate,(e.act σ).spectrum]
  exact h σ ((e.act σ).point y)

theorem integral_iff : IntegralSpectra Q (e.pull A) ↔ IntegralSpectra P A :=
  ⟨fun h => e.pull_inverse A ▸ e.symm.integral_pull h,e.integral_pull⟩

/-- Neither mark nor change of plane needs algebraic coefficients. The
affine multipliers in each conjugate equation are conjugated separately. -/
theorem omitsDisks_iff (V : Variation (model P) r) (x : punctured P) (y : punctured Q) :
    OmitsDisks (V.pullback e.regular) y ↔ OmitsDisks V x := by
  let K := chosenModel V
  have h (σ : ArithmeticAut) : AnalyticOnNhd ℂ (conjugate σ (e.pull K.coeff)) (punctured (Q.image σ)) := by
    rw [e.pull_conjugate]
    exact (e.act σ).analytic (analytic_image K.normalized σ)
  rw [omitsDisks_iff_spectra (e.realization K.realization) (e.fitted K.normalized.fitted).logarithmicEnds h,
    omitsDisks_iff_spectra K.realization K.normalized.fitted.logarithmicEnds (analytic_image K.normalized),e.integral_iff]

end AffineSites
end
end ZilberPink.ScottMotion
