import ZilberPink.SeparatedSpectrumProjection
import ZilberPink.SeparatedSpectrumTest

/-!
# The separated equations have quantitatively separated ordered punctures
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

theorem Eligible.ordered {b : ℕ} {a : Vec (size d l b 0)} (he : Eligible V x d l b a) :
    Separation.SeparatedOn (parameterClosure (polesOf d l b 0 a)) (polesOf d l b 0 a) := by
  have hj : Injective (poleSlot d l b) := fun i j h => he.distinct (congrArg a h)
  exact he.separated.coordinates hj

def PunctureTest : Prop :=
  ∀ (P : Finset ℂ), 0 ∈ P → 1 ∈ P → ¬ RankBound P 1 →
    ∀ (l : ℕ) (u : Vec l), Injective u → Finset.univ.image u = P →
      Separation.SeparatedOn (parameterClosure u) u → OmissionTest P

theorem integral_iff_punctures : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ PunctureTest := by
  constructor
  · intro h
    have hh := traceTest_iff_integral.mpr h
    exact ⟨hh.isolatedPoles,fun P _ _ _ _ _ _ _ _ => traceTest_iff_all.mp hh P⟩
  rintro ⟨hi,h⟩
  apply integral_iff_separated.mpr
  refine ⟨hi,?_⟩
  intro P r V x d l b a he
  have hh := h P he.zero_mem he.one_mem he.rank l _ he.distinct he.poles he.ordered
  exact (omitsDisks_iff_spectra he.realized.some he.normal.fitted.logarithmicEnds
    (analytic_image he.normal)).mp (hh.omits V x)

end
end ZilberPink.ScottMotion.SeparatedSpectrum
