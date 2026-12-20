import ZilberPink.SeparatedSpectrumCriterion
import ZilberPink.SeparatedSpectrumRay

/-!
# Testing only positive real increments of finite ordinary trace readings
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

open TubeModel Separation

theorem Eligible.reading_integral {b : ℕ} {a : Vec (size d l b 0)} (he : Eligible V x d l b a)
    (γ : Path x x) : reading (primary d l b 0) γ a ∈ range (fun m : ℤ => (m:ℂ)) := by
  apply bettiSpectrum_integral V x
  rw [bettiSpectrum_eq he.realized.some]
  exact ⟨x,γ,rfl,rfl⟩

def IntervalTest : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (model P) r) (x : punctured P)
    (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)),
    Eligible V x d l b a → ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S, OneSided a (reading (primary d l b 0) γ)

/-- This condition tests only real values strictly between the original
integer reading and the next integer. It places no bound on degrees or
heights, and requires nothing of readings off that interval. -/
def AlgebraicIntervalTest : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (model P) r) (x : punctured P)
    (d : Fin r → ℤ) (l b : ℕ) (a : Vec (size d l b 0)),
    Eligible V x d l b a → ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S,
      ∀ᶠ t in 𝓝 a, SeparatedOn (parameterClosure a) t → ∀ q ∈ Ioo (0:ℝ) 1,
        reading (primary d l b 0) γ t - reading (primary d l b 0) γ a = (q:ℂ) →
          IsAlgebraic ℚ (reading (primary d l b 0) γ t)

theorem LocalTraceTest.algebraic_interval (ht : LocalTraceTest) : AlgebraicIntervalTest := by
  intro P r V x d l b a he
  obtain ⟨S,hS,hs⟩ := ht _ _ V x _ _ _ _ he
  refine ⟨S,hS,fun γ hγ => ?_⟩
  filter_upwards [(hs γ hγ).constant (analytic_reading he.denominator γ)] with t ht hh q hq h
  rw [ht (mem_parameterClosure.mp hh.1),sub_self] at h
  exact ((Complex.ofReal_ne_zero.mpr hq.1.ne') h.symm).elim

theorem AlgebraicIntervalTest.interval (ht : AlgebraicIntervalTest) : IntervalTest := by
  intro P r V x d l b a he
  obtain ⟨S,hS,hs⟩ := ht _ _ V x _ _ _ _ he
  exact ⟨S,hS,fun γ hγ => .of_countable (Algebraic.countable ℚ ℂ) (hs γ hγ)⟩

theorem IntervalTest.omission (ht : IntervalTest) : LocalTraceTest := by
  intro P r V x d l b a he
  obtain ⟨S,hS,hs⟩ := ht _ _ V x _ _ _ _ he
  exact ⟨S,hS,fun γ hγ => (hs γ hγ).omission he.separated (analytic_reading he.denominator γ)⟩

theorem integral_iff_interval : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ IntervalTest := by
  rw [integral_iff_local]
  exact and_congr_right fun _ => ⟨fun h => h.algebraic_interval.interval,IntervalTest.omission⟩

theorem integral_iff_algebraic_interval : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ AlgebraicIntervalTest := by
  rw [integral_iff_local]
  exact and_congr_right fun _ => ⟨LocalTraceTest.algebraic_interval,fun h => h.interval.omission⟩

theorem analyticZilberPink_iff_rational_of_interval (hi : AlgebraicIsolatedPoles) (ht : IntervalTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational hi ht.omission

end
end ZilberPink.ScottMotion.SeparatedSpectrum
