import ZilberPink.IntegralCentersStable
import ZilberPink.RigidDataPoles

/-!
# Reduction of the analytic conjecture via isolated and separated punctures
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

variable (hi : AlgebraicIsolatedPoles) (hm : SeparatedMarks)
include hi hm

theorem realization_of_separated {r : ℕ} (V : Variation (AffineLine.model P) r) :
    Nonempty (V.MovingLoopRealization (AffineLine.smooth P)) := by
  obtain ⟨w,hw,⟨D⟩⟩ := envelope_nonempty P
  exact D.realization_of_persistent (fun _ E => D.persistent_of_separated hw E hi hi.threePointConnections hm) V

theorem one_match_of_separated : OneArithmeticMatch := by
  intro p hp _ A V z hv _ _ _ _
  apply AffinePrincipal.full_match_of_plane p hp _ V z hv
  intro W x hx
  obtain ⟨R⟩ := realization_of_separated hi hm W.V
  rw [W.arithmeticFullMatches_of_loopRealization (A := ClosedFamily.plane _) hx R]
  exact ⟨x,mem_univ _⟩

/-- The two premises of this equivalence and the rational point
estimate on the right remain open in the generality stated. -/
theorem analyticZilberPink_iff_rational_of_separated :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rationalPoints_of_oneMatch (one_match_of_separated hi hm)


end TubeModel
end
end ZilberPink.Coordinates
