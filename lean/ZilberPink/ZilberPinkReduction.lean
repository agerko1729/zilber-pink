import ZilberPink.PeriodGeometry
import ZilberPink.PeriodReachReduction
import ZilberPink.SectorJetPowers

/-!
# Reduction of the atypical-locus conjecture to arithmetic realization and estimates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

theorem singularPreimages : SingularPreimages :=
  fun B _ V _ _ _ _ hΓ hl => V.isClosed_hodgeSingular_preimage B.smooth hΓ hl.domain

/-- Global optimal finiteness suffices at every domain level. -/
theorem domainFiniteness_of_optima (hf : ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r), V.FiniteOptima) :
    DomainFiniteness :=
  fun X _ _ n M hs r V _ _ hΓ hl => V.chosen_of_finiteOptima hs hΓ hl (hf ⟨X,n,M,hs⟩ r V)

/-- The arithmetic premise includes both the existence of the realization
and the interior, height and boundary tests on its ordinary powers. -/
theorem domainFiniteness_of_jets (h : CurveAndHigherJetTests) : DomainFiniteness :=
  domainFiniteness_of_optima (fun B _ V => h.finiteOptima B V)

theorem arithmeticFiniteness_of_jets (h : CurveAndHigherJetTests) : ArithmeticFiniteness :=
  (domainFiniteness_of_jets h).arithmetic

/-- Conditional. This library does not establish the arithmetic premise. -/
theorem atypicalLocus_of_jets (h : CurveAndHigherJetTests) : AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_jets h).atypicalLocus

theorem atypicalLocus_of_sectors (h : CurveAndHigherSectorMeasurements) : AtypicalLocusConjecture :=
  atypicalLocus_of_jets h.jetTests
end
end ZilberPink.Coordinates
