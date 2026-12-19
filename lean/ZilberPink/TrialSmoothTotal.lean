import ZilberPink.TrialSmoothIntegral
import ZilberPink.TrialSmoothLoad

/-!
# One smoothing scale gives a uniform integral bound on every measurable subset
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)
variable {D : Set ℂ} (B : Plateau D X.base)

theorem total_uniform (hi : IntegrableOn H.baseDensity X.base) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (U : Set ℂ) (Q : Deformation U) (t : ℂ) (S : Set ℂ),
      MeasurableSet S → S ⊆ X.base →
        (Q.reference (approx H B n) t).total (Q.domains S t) ≤
        (Q.reference H t).total (Q.domains S t) + ε := by
  let a := volume.real (tsupport B.f)
  have ha : 0 ≤ a := measureReal_nonneg
  let δ := ε / (1+a)
  have hδ : 0 < δ := div_pos he (by linarith)
  have hε : a * δ ≤ ε := by
    have hd : δ * (1+a) = ε := div_mul_cancel₀ _ (by linarith)
    linarith only [hd,hδ]
  filter_upwards [load_uniform H B hδ] with n hn U Q t S hs hx
  rw [Q.total_load _ _ hs,Q.total_load _ _ hs]
  have hg := (load_integrable _ Q t (integrable H B n hi)).mono_set hx
  have hf := (load_integrable _ Q t hi).mono_set hx
  have hh := integral_bound hs B.compact hg hf hδ.le (hn U Q t)
    (fun z hz => load_off H B Q t n (hx hz.1) hz.2)
  exact hh.trans (by dsimp only [a] at hε; linarith only [hε])


end
end ZilberPink.Energy.TrialSmooth
