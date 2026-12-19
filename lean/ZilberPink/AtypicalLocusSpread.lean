import ZilberPink.AtypicalLocusHigher
import ZilberPink.DenseRealization
import ZilberPink.LowDomainOptima

/-!
# Restricting the comparison premise to bases with a split exact sequence

Use smooth dense pieces of regular pullbacks to control the optima.
No spread hypothesis on the original base is required.
-/

namespace ZilberPink.Coordinates

/-- A comparison only on bases admitting injective fiber maps and
a split exact loop sequence after spreading, at every marked point. -/
def FaithfulComparisons : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) → 4 ≤ r → 2 ≤ V.data.a (whole B.X) →
    (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ R : V.MovingLoopRealization B.smooth, R.B.ComparedPowers R.W

theorem FaithfulComparisons.finiteOptima (h : FaithfulComparisons)
    (B : ModelObj) {r : ℕ} (V : Variation B.M r) : V.FiniteOptima := by
  apply V.finiteOptima_iff_faithful_pullbacks.mpr
  intro C f hf hp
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
  obtain ⟨R,hR⟩ := h C r W hp hr ha hm
  apply R.finiteOptima _ _ isClosed_univ
  apply (R.B.arithmeticJointFinite_iff_powers R.W R.stable).mpr
  exact fun i A hA => (hR.measured.descend R.stable i A hA).1

theorem arithmeticFiniteness_of_faithful_comparisons
    (hr : FaithfulComparisons) (hg : HigherPeriodGeometry) : ArithmeticFiniteness := by
  apply arithmeticFiniteness_iff_integral.mpr
  intro X _ _ n M hs r V z Γ hΓ hl hQ hI hk hp hd hc
  rw [← V.hodgeSingular_eq hΓ hQ (V.normalizes_of_preserves_domain hs z hl.1) hs]
  let B : ModelObj := ⟨X,n,M,hs⟩
  refine V.domainConclusion_of_finiteOptima hs hΓ ?_ (hr.finiteOptima B V)
  by_cases h : M.ClassicallyCompact
  · exact V.domainGeometry_compact hs hΓ hl.domain h
  · exact noncompactGeometry_iff_higher.mpr hg X n M hs r V hk hp hd h z Γ hΓ hl hQ hI

theorem atypicalLocus_of_faithful_comparisons
    (hr : FaithfulComparisons) (hg : HigherPeriodGeometry) : AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_faithful_comparisons hr hg).atypicalLocus

end ZilberPink.Coordinates
