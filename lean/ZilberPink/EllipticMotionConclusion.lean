import ZilberPink.EllipticMotionPositive
import ZilberPink.EllipticMotionZero

/-!
# Integral ordinary conjugate traces in rank at most two on any complex punctured line
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Infinitesimal Matrix PathCover DiskFlow LogDegree OrbitDescent.Jet PlaneVariation FilteredLine.LineJet
namespace EllipticMotion
variable {x u : ℂ} {P : Finset ℂ} {σ : ArithmeticAut}

open Equations Equations.Filtered ScottMotion AffineLine
variable {r : ℕ} {V : Variation (model P) r}

/-- There is no arithmetic restriction on the poles, the weight, the indices
of the Hodge filtration or the mark. -/
theorem of_rank_le_two (V : Variation (model P) r) (hr : r ≤ 2) (w : punctured P) :
    OmitsDisks V w := by
  by_cases h : V.data.p (whole (Space P)) = 0
  · exact of_period_zero h
  have hn : 0 < V.data.p (whole (Space P)) := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm h)
  obtain ⟨i,j,he⟩ := V.adjacent_of_positive_period hn
  have hij : i ≠ j := by rintro rfl;omega
  have hr' : r = 2 := by omega
  subst r
  exact Legendre.EllipticMotion.positive hn w

/-- This concerns ordinary complex loops for the conjugated differential
equation. It does not specify a profinite Galois identification of those loops. -/
theorem integral_spectra {A : ℂ → Mat r} (C : Realization V A) (hA : LogarithmicEnds P A) (hr : r ≤ 2) :
    IntegralSpectra P A :=
  (omitsDisks_iff_spectra C hA (analytic_conjugates (C.regular_of_logarithmicEnds hA))).mp
    (of_rank_le_two V hr (defaultMark P))

theorem realization (V : Variation (model P) r) (hr : r ≤ 2) :
    Nonempty (V.MovingLoopRealization (smooth P)) :=
  realization_of_omission (of_rank_le_two V hr (defaultMark P))
end EllipticMotion
end
end ZilberPink.Fuchsian
