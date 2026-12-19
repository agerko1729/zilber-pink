import ZilberPink.PeriodDominantConclusion

/-!
# The arithmetic and geometric requirements for the atypical locus
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- A single dominant map from a smooth model admitting crossing
    charts on a compact cover. The pullback monodromy is torsion-free. -/
def DominantPresentations : Prop := ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r), V.FreeDominant

theorem DominantPresentations.imageGeometry (h : DominantPresentations) : HigherImageGeometry := by
  intro X _ _ n M hs r V _ _ _ _ _ z Γ hΓ hl _ _
  apply (V.domainGeometry_iff_residualImage hs hΓ hl.domain).mp
  exact (h ⟨X,n,M,hs⟩ r V).geometry hs hΓ hl.domain

theorem DominantPresentations.of_realizations (hc : CrossingPresentations)
    (hr : ∀ B : ModelObj, B.M.FiniteLoopRealization) : DominantPresentations :=
  fun B _ V => ((V.freePullback_of_realization (Classical.arbitrary B.X) (hr B)).crossing hc).dominant

theorem arithmeticFiniteness_of_jets_and_presentations (ha : CurveAndHigherJetTests)
    (hg : DominantPresentations) : ArithmeticFiniteness :=
  arithmeticFiniteness_of_jets_and_image_geometry ha hg.imageGeometry

theorem atypicalLocus_of_jets_and_presentations (ha : CurveAndHigherJetTests)
    (hg : DominantPresentations) : AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_jets_and_presentations ha hg).atypicalLocus

theorem atypicalLocus_of_sectors_and_presentations (ha : CurveAndHigherSectorMeasurements)
    (hg : DominantPresentations) : AtypicalLocusConjecture :=
  atypicalLocus_of_jets_and_presentations ha.jetTests hg

end
end ZilberPink.Coordinates
