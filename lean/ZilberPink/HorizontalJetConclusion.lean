import ZilberPink.HorizontalJetPowers
import ZilberPink.AtypicalLocusResidual

/-!
# An atypical-locus reduction without the small-section hypothesis

Only the chosen realizing systems need satisfy the power
tests. Their existence with those comparisons and the
remaining higher-dimensional geometry are inputs.
-/

namespace ZilberPink.Coordinates

open Set

def CurveAndHigherJetTests : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ R : V.MovingLoopRealization B.smooth, R.B.DropJetPowers R.W

theorem CurveAndHigherComparisons.jetTests (h : CurveAndHigherComparisons) : CurveAndHigherJetTests := by
  intro B r V hB hd hv ha hm
  obtain ⟨R,hR⟩ := h B r V hB hd hv ha hm
  exact ⟨R,hR.measured.dropJetPowers R.stable⟩

theorem CurveAndHigherJetTests.finiteOptima (h : CurveAndHigherJetTests)
    (B : ModelObj) {r : ℕ} (V : Variation B.M r) : V.FiniteOptima := by
  apply V.finiteOptima_iff_faithful_curves_and_higher.mpr
  intro C f hf hp hd
  let W := V.pullback hf
  by_cases hr : 4 ≤ r
  swap
  · exact W.finite_optima_low_rank (by omega) isClosed_univ
  by_cases ha : 2 ≤ W.data.a (whole C.X)
  swap
  · exact W.finite_optima_of_domain_le_one (by omega) isClosed_univ
  by_cases hm : ∀ x, 4 ≤ W.monodromyDimension x
  swap
  · push Not at hm
    obtain ⟨x,hx⟩ := hm
    exact W.finiteOptima_of_orbitSpread (W.spread_of_small_monodromy C.smooth x (by omega)) _ isClosed_univ
  obtain ⟨R,hR⟩ := h C r W hp hd hr ha hm
  apply R.finiteOptima _ _ isClosed_univ
  apply (R.B.arithmeticJointFinite_iff_powers R.W R.stable).mpr
  exact hR.finite R.stable

theorem arithmeticFiniteness_of_drop_jets
    (hr : CurveAndHigherJetTests) (hg : HigherPeriodGeometry) : ArithmeticFiniteness := by
  apply arithmeticFiniteness_iff_integral.mpr
  intro X _ _ n M hs r V z Γ hΓ hl hQ hI hk hp hd hc
  rw [← V.hodgeSingular_eq hΓ hQ (V.normalizes_of_preserves_domain hs z hl.1) hs]
  let B : ModelObj := ⟨X,n,M,hs⟩
  refine V.domainConclusion_of_finiteOptima hs hΓ ?_ (hr.finiteOptima B V)
  by_cases h : M.ClassicallyCompact
  · exact V.domainGeometry_compact hs hΓ hl.domain h
  · exact noncompactGeometry_iff_higher.mpr hg X n M hs r V hk hp hd h z Γ hΓ hl hQ hI

theorem atypicalLocus_of_drop_jets
    (hr : CurveAndHigherJetTests) (hg : HigherGeometryBeyondFiniteBoundary) : AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_drop_jets hr (higherPeriodGeometry_iff_beyond_finite_boundary.mpr hg)).atypicalLocus

end ZilberPink.Coordinates
