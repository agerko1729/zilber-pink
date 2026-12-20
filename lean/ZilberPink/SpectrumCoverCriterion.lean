import ZilberPink.SpectrumCoverSpacing
import ZilberPink.SeparatedSpectrumUniversal

/-!
# Ordinary trace tests on real configurations
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace RealSites
open TubeModel SeparatedSpectrum

theorem integral_iff_targets (l : ℕ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    IntegralConjugateTraces ↔ ∀ P, Targets l ε P → OmissionTest P := by
  rw [←traceTest_iff_integral,traceTest_iff_all]
  exact ⟨fun h P _ => h P,of_targets hε⟩

def SampleTest (l : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ P, Targets l ε P → ∀ r, ∀ V ∈ adjointList P r, HasRealSamples V (defaultMark P)

theorem integral_iff_samples (l : ℕ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    IntegralConjugateTraces ↔ SampleTest l ε := by
  rw [integral_iff_targets l hε]
  constructor
  · intro h P hp r V _
    exact (hasRealSamples_iff (defaultMark_algebraic P)).mpr ((h P hp).omits V _)
  intro h P hp r V hV
  exact omitsDisks_iff_readings.mp ((hasRealSamples_iff (defaultMark_algebraic P)).mp (h P hp r V hV))

theorem analyticZilberPink_iff_rational_of_samples {l : ℕ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (h : SampleTest l ε) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces ((integral_iff_samples l hε).mpr h)

end RealSites
end
end ZilberPink.ScottMotion
