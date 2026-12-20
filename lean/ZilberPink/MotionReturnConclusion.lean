import ZilberPink.MotionReturnTest
import ZilberPink.IntegralCentersConclusion

/-!
# A sufficient complex-parameter test using finitely many ordinary loop traces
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

/-- On a configuration still exceptional, test one algebraic mark
and one moving Lie split per full weight-zero variation. -/
def ExceptionalTraceTest : Prop :=
  ∀ (P : Finset ℂ), AlwaysExceptional P → (∃ u ∈ P, ¬ IsAlgebraic ℚ u) →
    (RankBound P 1 → P ∈ isolatedConfigurations) →
    ∀ (V : WeightedVariation (AffineLine.model P) 0) (z : AffineLine.Space P),
      V.V.FullMonodromyLie (AffineLine.smooth P) z → ∃ (x : punctured P)
        (E : V.V.MonodromySplit (AffineLine.smooth P) (ClosedFamily.mark x)),
        IsAlgebraic ℚ x.val ∧ OmitsDisks E.moving.variation x

theorem exceptionalMatch_of_omissions (h : ExceptionalTraceTest) : ExceptionalArithmeticMatch := by
  intro p hp _ ha A V z hv _ _ _ _
  apply AffinePrincipal.full_match_of_plane p hp _ V z hv
  intro W b hW
  let P := AffinePrincipal.punctureSet p
  have hi : Nonempty (W.V.MovingLoopRealization (AffineLine.smooth P)) := by
    by_cases hc : RankBound P 1 ∧ (P ∈ isolatedConfigurations → ∀ z ∈ P, IsAlgebraic ℚ z)
    · exact realization_rank_one hc.1 hc.2 W.V
    have hn : ∃ u ∈ P, ¬ IsAlgebraic ℚ u := by
      by_contra! hn
      exact hc ⟨fun v hv ha => (ha.transcendental 0) (hn _ (hv 0)),fun _ => hn⟩
    have hm : RankBound P 1 → P ∈ isolatedConfigurations := by
      intro hh
      by_contra ht
      exact hc ⟨hh,fun hs => (ht hs).elim⟩
    obtain ⟨x,E,hx,ho⟩ := h P ha hn hm W b hW
    exact realization_of_motion hx E (ho.aligns hx)
  rw [W.arithmeticFullMatches_of_loopRealization (A := ClosedFamily.plane _) hW hi.some]
  exact ⟨b,mem_univ _⟩

/-- The rational point test and the exceptional trace test are unproved. -/
theorem analyticZilberPink_iff_rational_of_omissions (h : ExceptionalTraceTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rationalPoints_of_exceptionalMatch (exceptionalMatch_of_omissions h)


end TubeModel
end
end ZilberPink.Coordinates
