import ZilberPink.BKUEmbedded
import ZilberPink.ZilberPinkAllLevels
import ZilberPink.ClosedAtypicalAnalytic

/-!
# The exact remaining estimate for the pure integral conjecture at proper levels
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

theorem conjecture_iff_analytic : Conjecture ↔ AnalyticZilberPink := by
  refine ⟨fun h => h.points.analytic,?_⟩
  intro h B r D z Γ hg hi hf _ hp
  have hl := D.atlas.arithmeticLevel_of_connected B.smooth z hi hf
  rw [atypical_eq D.atlas hg B.smooth hl.domain hp]
  exact (h B r D z Γ hg hl).finite_maximal

/-- The right-hand side is an open mathematical estimate. No general
existence theorem for algebraic period models is required. -/
theorem conjecture_iff_projectors : Conjecture ↔ PairProjector.ComplexEstimate :=
  conjecture_iff_analytic.trans analyticZilberPink_iff_pairProjectors

theorem of_projectors (bound : PairProjector.ComplexEstimate) : Conjecture :=
  conjecture_iff_projectors.mpr bound

theorem of_arithmetic
    (traces : ScottMotion.RealSites.PoleData.ResidualCertificates)
    (algebraicPoints : PairProjector.ArithmeticEstimate)
    (envelopes : PairProjector.EnvelopeEstimate) : Conjecture :=
  conjecture_iff_analytic.mpr
    ((analyticZilberPink_iff_irreducibleEstimates traces).mpr ⟨algebraicPoints,envelopes⟩)

theorem of_comparisons
    (realizations : RemainingRealizations) (comparisons : ArithmeticPowerComparisons) : Conjecture :=
  conjecture_iff_analytic.mpr (analyticZilberPink_of_remaining realizations comparisons)

/-- The version requiring a dominant algebraic period model at each
arithmetic level inside the generic group has one more obligation. -/
theorem algebraic_iff : IntegralHodgeLocusConjecture ↔ GenericPeriodModels ∧ Conjecture := by
  rw [integralHodgeLocusConjecture_iff,conjecture_iff_projectors]

theorem allLevels_iff : AllLevelLocusConjecture ↔ AlgebraicPeriodModels ∧ Conjecture := by
  rw [allLevelLocusConjecture_iff,conjecture_iff_projectors]

/-- The maximal members cover the proper closed locus. This holds
at any admissible proper level if the universal neat-level conjecture holds. -/
theorem Conjecture.locus (h : Conjecture) (B : ModelObj) {r : ℕ} (D : StalkVariation B.M r)
    (z : B.X) (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel B.smooth z Γ) (hp : IsProperMap (D.atlas.hodgePeriodMap hg B.smooth)) :
    FiniteLocus (atypical D.atlas hg) ∧ ZilberPink.locus (atypical D.atlas hg) ≠ univ := by
  rw [atypical_eq D.atlas hg B.smooth hl.domain hp]
  exact ⟨finiteLocus_of_finite_max B.smooth.1 _ (conjecture_iff_analytic.mp h B r D z Γ hg hl).finite_maximal,
    D.atlas.atypicalBySheaf_ne_univ (B:=B) hg hl.domain⟩

end
end ZilberPink.Coordinates.BKU
