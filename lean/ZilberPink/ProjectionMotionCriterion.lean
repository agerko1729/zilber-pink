import ZilberPink.ProjectionMotionValues
import ZilberPink.ProjectionMotionExceptional
import ZilberPink.MotionRestrictionExceptional
import ZilberPink.IsolationTransferCriterion

/-!
# Equivalent forms of the universal test on complex parameters
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open PathCover Fuchsian Fuchsian.Infinitesimal Equations.Filtered

open ScottMotion LogDegree PlaneVariation ConjugateReturn

theorem traceTest_iff_no_exceptional :
    ExceptionalTraceTest ↔ ∀ P : Finset ℂ, ¬ AlwaysExceptional P := by
  refine ⟨fun h P he => not_exceptional_of_omissions (universal_of_exceptional ⟨P,he⟩ h) P he,?_⟩
  exact fun h P he => (h P he).elim

theorem traceTest_iff_all :
    ExceptionalTraceTest ↔ ∀ P : Finset ℂ, OmissionTest P :=
  traceTest_iff_no_exceptional.trans ⟨omissions_of_nonexceptional,not_exceptional_of_omissions⟩

theorem ExceptionalTraceTest.isolatedPoles (h : ExceptionalTraceTest) : AlgebraicIsolatedPoles :=
  isolatedPoles_iff_singletons.mpr (fun v => traceTest_iff_no_exceptional.mp h {v})

/-- A sufficient test for the complex-parameter reduction, still open.
Conjugate a normalized equation over the algebraic numbers. Every
trace of ordinary analytic continuation of the new equation must be
an integer. The loops need no identification with the original loops. -/
def IntegralConjugateTraces : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (model P) r)
    (A : ℂ → Mat r) (d : Fin r → ℤ), Nonempty (Realization V A) →
    NormalSplit P A d → IntegralSpectra P A

theorem traceTest_iff_integral :
    ExceptionalTraceTest ↔ IntegralConjugateTraces := by
  rw [traceTest_iff_all]
  constructor
  · rintro h P r V A d ⟨R⟩ hn
    exact (omitsDisks_iff_spectra R hn.fitted.logarithmicEnds (analytic_image hn)).mp
      ((h P).omits V (defaultMark P))
  intro h P
  apply (omissionTest_iff_all P).mpr
  intro r V
  have hx := defaultMark_algebraic P
  obtain ⟨d,Y,Z,T,e,b,L,N,n,C,S,hS,H⟩ := exists_hodge_chart V (defaultMark P) hx (0 : Vec 0)
  letI := hS
  obtain ⟨R,_⟩ := H.based.realized
  have hn := H.based.normal
  exact (omitsDisks_iff_spectra R hn.fitted.logarithmicEnds (analytic_image hn)).mpr
    (h P r V _ d ⟨R⟩ hn)

theorem analyticZilberPink_iff_rational_of_integral_traces (h : IntegralConjugateTraces) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_omissions (traceTest_iff_integral.mpr h)

end TubeModel
end
end ZilberPink.Coordinates
