import ZilberPink.MarkedGermEquations
import ZilberPink.IntegralCentersCurve

/-!
# A criterion via local algebraicity requiring no quantitative separation or connection descent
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

/-- Relative algebraicity in puncture coordinates on each indicated
marking. The coefficients need not be algebraic numbers. -/
def AlgebraicMarkingGerms : Prop :=
  ∀ (k : ℕ) (u : Vec k), Injective u → ¬ RankBound (Finset.univ.image u) 1 → PolynomialMarks u

variable (hi : AlgebraicIsolatedPoles) (hm : AlgebraicMarkingGerms)
include hi hm

theorem realization_of_marking_germs {r : ℕ} (V : Variation (AffineLine.model P) r) :
    Nonempty (V.MovingLoopRealization (AffineLine.smooth P)) := by
  by_cases h : RankBound P 1
  · exact realization_rank_one h (hi P) V
  obtain ⟨w,hw,⟨D⟩⟩ := envelope_nonempty P
  have he := (D.poleTuple_image D.b).trans D.center
  have hl := (polynomialMarks_iff hi _).mp (hm _ _ (D.poleTuple_injective D.b) (he.symm ▸ h))
  exact D.realization_of_persistent (fun _ E => D.persistent_local hw E hl) V

theorem one_match_of_marking_germs : OneArithmeticMatch := by
  intro p hp _ A V z hv _ _ _ _
  apply AffinePrincipal.full_match_of_plane p hp _ V z hv
  intro W x hx
  obtain ⟨R⟩ := realization_of_marking_germs hi hm W.V
  rw [W.arithmeticFullMatches_of_loopRealization (A := ClosedFamily.plane _) hx R]
  exact ⟨x,mem_univ _⟩

/-- Local algebraicity of the marking germ goes beyond
holomorphicity. Both hypotheses and the rational point test are open. -/
theorem analyticZilberPink_iff_rational_of_germs :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rationalPoints_of_oneMatch (one_match_of_marking_germs hi hm)


end TubeModel
end
end ZilberPink.Coordinates
