import ZilberPink.SeparatedSpectrumLocal
import ZilberPink.SeparatedSpectrumTest

/-!
# Equivalent local arithmetic tests for the separated equations
-/

namespace ZilberPink.ScottMotion.SeparatedSpectrum

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open Energy.Characters LogDegree ArithmeticKernel FrameTuple FreeCoordinates GaugeFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {P Q : Finset ℂ} {x : punctured P}
    {V : Variation (model P) r} {A : ℂ → Mat r}
    {d : Fin r → ℤ} {W : Slots d l → Ring h} {s : Fin l → Fin h} {u : Vec h}

open TubeModel

/-- Each eligible tuple uses a finite character test. Nearby separated
coefficients need no additional polarized realizability. -/
def LocalTraceTest : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (model P) r) (x : punctured P)
    (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)),
    Eligible V x d l b a → LocalTest (primary d l b 0) x a

def LocalRealTest : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (model P) r) (x : punctured P)
    (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)),
    Eligible V x d l b a → ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S,
      ∀ᶠ t in 𝓝 a, Separation.SeparatedOn (parameterClosure a) t → (reading (primary d l b 0) γ t).im = 0

theorem Test.real (ht : Test) : LocalRealTest := by
  intro P r V x d l b a he
  obtain ⟨S,hS⟩ := exists_detectsTraces x r
  exact ⟨S,hS,fun γ _ => real_near_of_integral (s:=poleSlot d l b) (ht _ _ V x _ _ _ _ he) he.distinct he.poles γ⟩

theorem LocalRealTest.omission (ht : LocalRealTest) : LocalTraceTest := by
  intro P r V x d l b a he
  obtain ⟨S,hS,hs⟩ := ht _ _ V x _ _ _ _ he
  exact ⟨S,hS,fun γ hγ => .of_real (hs γ hγ)⟩

theorem LocalTraceTest.test (ht : LocalTraceTest) : Test := by
  intro P r V x d l b a he
  exact (ht _ _ V x _ _ _ _ he).integral (s:=poleSlot d l b) he.ordinary he.distinct he.poles
    he.denominator he.normal he.realized.some

theorem integral_iff_local : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ LocalTraceTest := by
  rw [integral_iff_separated]
  exact and_congr_right fun _ => ⟨fun h => h.real.omission,LocalTraceTest.test⟩

theorem integral_iff_real : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ LocalRealTest := by
  rw [integral_iff_separated]
  exact and_congr_right fun _ => ⟨Test.real,fun h => h.omission.test⟩

theorem analyticZilberPink_iff_rational (hi : AlgebraicIsolatedPoles) (ht : LocalTraceTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_iff_local.mpr ⟨hi,ht⟩)

end
end ZilberPink.ScottMotion.SeparatedSpectrum
