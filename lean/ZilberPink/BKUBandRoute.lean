import ZilberPink.BKUBandCriterion
import ZilberPink.BKULoopOptima
import ZilberPink.BKURealizations
import ZilberPink.TraceEvidenceDescent
import ZilberPink.TraceEvidenceCriterion

/-!
# Arithmetic comparisons on one system for each irreducible input
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

open AffinePrincipal

/-- Only inputs with positive period dimension and a possible loss
of at least two need estimates. A linear map of loop matrices
allows the comparison system itself to depend on the input. -/
def RelativeComparisons : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0),
    let B := obj (rationalMap d q) (rationalMap_ne hq)
    ∀ (r : ℕ) (V : Variation B.M r), V ∈ B.movingRepresentatives r →
      ∀ Y : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) → 0 < V.data.p Y →
        (∃ x ∈ (Y : Set B.X), 2 ≤ V.data.a Y - V.pointOrbitRank x) →
        ∃ (W : WeightedVariation B.M 0) (z : B.X) (F : Mat W.r →ₗ[ℂ] Mat r),
          V.FullMonodromyLie B.smooth z ∧ W.V.LoopMap V z F ∧
          ∃ u : B.X, OptimumTest W.V (exists_controlledPaths W.V u).choose Y

theorem RationalComparisons.relative (h : RationalComparisons) : RelativeComparisons := by
  intro d q hq B r V hV Y hY _ _
  have hm := B.movingRepresentatives_subset r hV
  obtain ⟨z,hz,_⟩ := hm.2.2.2.2.2
  obtain ⟨hh,hj,he⟩ := h d q hq r V hV _ hY
  have hγ := (exists_controlledPaths V z).choose_spec
  have ha := rationalMap_algebraic q
  exact ⟨⟨r,V,hm.1⟩,z,LinearMap.id,hz,fun _ => rfl,z,
    hγ.optimumTest_of_bands ha hm.1 hY (hγ.relativeBands ha hm.1 hY hh hj he)⟩

theorem RelativeComparisons.rational (h : RelativeComparisons) : RationalPointTest := by
  apply RationalWholeTest.pointTest
  apply rationalWholeTest_iff_representatives.mpr
  intro d q hq B r V hV Y hY hp hd
  obtain ⟨W,z,F,hz,hF,u,hW⟩ := h d q hq r V hV Y hY hp hd
  have hγ := (exists_controlledPaths W.V u).choose_spec
  have hs := hγ.finite_descent_of_optimumTest (rationalMap_algebraic q) W.weight hY hW
  have he := W.weight.trans (B.movingRepresentatives_subset r hV).1.symm
  exact hs.1.subset (hF.optima_subset_of_full he hz _)

/-- Both the arithmetic estimate and the passage from the complex
base are hypotheses. The network captures a condition on the
original logarithmic differential equations. -/
theorem of_network_and_bands (traces : Fuchsian.Infinitesimal.TraceEvidence.NetworkTest)
    (arithmetic : RelativeComparisons) : Conjecture :=
  conjecture_iff_analytic.mpr
    ((Fuchsian.Infinitesimal.TraceEvidence.analyticZilberPink_iff_rational_of_network traces).mpr
      arithmetic.rational)

/-- A horizontal summand of an arithmetic flat connection after
a finite cover supplies the trace input for the residual equations. -/
theorem of_summands_and_bands (summands : Fuchsian.Infinitesimal.TraceEvidence.GeometricTest)
    (arithmetic : RelativeComparisons) : Conjecture :=
  conjecture_iff_analytic.mpr
    ((Fuchsian.Infinitesimal.TraceEvidence.analyticZilberPink_iff_rational_of_geometric summands).mpr
      arithmetic.rational)

theorem of_realizations_and_bands (realizations : RemainingRealizations)
    (arithmetic : RelativeComparisons) : Conjecture :=
  (iff_rational_of_realizations realizations).mpr arithmetic.rational


end
end ZilberPink.Coordinates.BKU
