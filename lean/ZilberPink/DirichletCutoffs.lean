import ZilberPink.YDRadialCutoff

/-!
# Compact exhaustion by smooth functions of vanishing Dirichlet energy
-/

namespace ZilberPink.Energy.Dirichlet

open Function Set Filter
open MeasureTheory
open scoped Topology ContDiff
noncomputable section

structure CutoffSequence (U : Set ℂ) where
  ψ : ℕ → ℂ → ℝ
  smooth : ∀ n, ContDiff ℝ ∞ (ψ n)
  bounds : ∀ n z, ψ n z ∈ Icc 0 1
  compact : ∀ n, HasCompactSupport (ψ n)
  inside : ∀ n, tsupport (ψ n) ⊆ U
  one : ∀ z ∈ U, ∀ᶠ n in atTop, ψ n =ᶠ[𝓝 z] fun _ => 1
  small : Tendsto (fun n => ∫ z in U, ‖fderiv ℝ (ψ n) z‖^2) atTop (𝓝 0)

end
end ZilberPink.Energy.Dirichlet
