import ZilberPink.ZilberPinkLevel
import ZilberPink.ZilberPinkFactors
import ZilberPink.AnalyticZilberPinkReduction

/-!
# Exactly which open hypotheses suffice for integral Zilber–Pink
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

theorem integralHodgeLocusConjecture_iff_generic :
    IntegralHodgeLocusConjecture ↔ GenericAlgebraicZilberPink := by
  constructor
  · intro h
    constructor
    · intro B r D z Γ hg hl he
      obtain ⟨T,i,j,m,N,F,hd,_⟩ := h B r D z Γ hg hl he
      exact ⟨T,i,j,m,N,F,hd⟩
    · intro B r D z Γ hg hl he T _ _ m N F hd
      exact (locusAtLevel_iff_finite (B:=B) (D:=D) F hl hd).mp (h B r D z Γ hg hl he)
  intro h B r D z Γ hg hl he
  obtain ⟨T,i,j,m,N,F,hd⟩ := h.1 B r D z Γ hg hl he
  letI := i
  letI := j
  exact locusAtLevel_of_finite (B:=B) (D:=D) F hd (h.2 B r D z Γ hg hl he T m N F hd)

/-- Both assertions on the right are open here. -/
theorem integralHodgeLocusConjecture_iff :
    IntegralHodgeLocusConjecture ↔ GenericPeriodModels ∧ PairProjector.ComplexEstimate :=
  integralHodgeLocusConjecture_iff_generic.trans genericAlgebraicZilberPink_iff_pairProjectors

theorem integralHodgeLocusConjecture_of_estimates
    (models : GenericPeriodModels) (bound : PairProjector.ComplexEstimate) : IntegralHodgeLocusConjecture :=
  integralHodgeLocusConjecture_iff.mpr ⟨models,bound⟩

/-- The separate arithmetic route has three additional mathematical inputs. -/
theorem integralHodgeLocusConjecture_of_arithmetic
    (models : GenericPeriodModels)
    (traces : ScottMotion.RealSites.PoleData.ResidualCertificates)
    (algebraicPoints : PairProjector.ArithmeticEstimate)
    (envelopes : PairProjector.EnvelopeEstimate) : IntegralHodgeLocusConjecture :=
  integralHodgeLocusConjecture_of_estimates models
    (analyticZilberPink_iff_pairProjectors.mp
      ((analyticZilberPink_iff_irreducibleEstimates traces).mpr ⟨algebraicPoints,envelopes⟩))

/-- A comparison route nearer to the manuscript. Geometry at the boundary
is proved here. Realization and the arithmetic comparisons are premises. -/
theorem integralHodgeLocusConjecture_of_comparisons
    (models : GenericPeriodModels)
    (realizations : RemainingRealizations) (comparisons : ArithmeticPowerComparisons) :
    IntegralHodgeLocusConjecture :=
  integralHodgeLocusConjecture_iff_generic.mpr ⟨models,
    analyticZilberPink_iff_genericFactored.mp (analyticZilberPink_of_remaining realizations comparisons)⟩

end
end ZilberPink.Coordinates
