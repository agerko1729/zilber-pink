import ZilberPink.PeriodFactorFaithful
import ZilberPink.AtypicalLocusInduction

/-!
# Comparison hypotheses on curves and in higher period dimension

A realization in period dimension one is only required
on a curve. The stable total space, its ordinary powers
and their comparison estimates can have larger dimension.
-/

namespace ZilberPink.Coordinates

open Set

def CurveAndHigherComparisons : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ R : V.MovingLoopRealization B.smooth, R.B.ComparedPowers R.W

/-- Finiteness on the powers of one realization suffices. In particular
there is no comparison on the fixed summands of an arbitrary system. -/
def CurveAndHigherPowers : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ R : V.MovingLoopRealization B.smooth, R.B.OrdinaryPowerFinite R.W

theorem CurveAndHigherComparisons.powers (h : CurveAndHigherComparisons) : CurveAndHigherPowers := by
  intro B r V hp hd hr ha hm
  obtain ⟨R,hR⟩ := h B r V hp hd hr ha hm
  exact ⟨R,fun i A hA => (hR.measured.descend R.stable i A hA).1⟩

theorem FaithfulComparisons.curvesAndHigher (h : FaithfulComparisons) : CurveAndHigherComparisons :=
  fun B r V hp _ => h B r V hp

theorem CurveAndHigherPowers.finiteOptima (h : CurveAndHigherPowers)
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
  exact R.finiteOptima ((R.B.arithmeticJointFinite_iff_powers R.W R.stable).mpr hR) _ isClosed_univ

theorem CurveAndHigherComparisons.finiteOptima (h : CurveAndHigherComparisons)
    (B : ModelObj) {r : ℕ} (V : Variation B.M r) : V.FiniteOptima :=
  h.powers.finiteOptima B V

theorem CurveAndHigherPowers.arithmeticFiniteness
    (hr : CurveAndHigherPowers) (hg : HigherPeriodGeometry) : ArithmeticFiniteness := by
  apply arithmeticFiniteness_iff_integral.mpr
  intro X _ _ n M hs r V z Γ hΓ hl hQ hI hk hp hd hc
  rw [← V.hodgeSingular_eq hΓ hQ (V.normalizes_of_preserves_domain hs z hl.1) hs]
  let B : ModelObj := ⟨X,n,M,hs⟩
  refine V.domainConclusion_of_finiteOptima hs hΓ ?_ (hr.finiteOptima B V)
  by_cases h : M.ClassicallyCompact
  · exact V.domainGeometry_compact hs hΓ hl.domain h
  · exact noncompactGeometry_iff_higher.mpr hg X n M hs r V hk hp hd h z Γ hΓ hl hQ hI

theorem arithmeticFiniteness_of_curves_and_higher
    (hr : CurveAndHigherComparisons) (hg : HigherPeriodGeometry) : ArithmeticFiniteness :=
  hr.powers.arithmeticFiniteness hg

theorem atypicalLocus_of_curves_and_higher
    (hr : CurveAndHigherComparisons) (hg : HigherPeriodGeometry) : AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_curves_and_higher hr hg).atypicalLocus

def InducedCurveAndHigherComparisons : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ∃ (z : B.X) (D : FaithfulSpread B z) (E : V.MonodromySplit B.smooth z)
      (L : D.MovingLift E) (F : CosetFrames L.H), L.HasFlags ∧
        ∀ (W : Variation D.S.M (F.q * E.s)) (hw : W.weight = 0),
          W.integerPiMatrices (D.i z) = F.induce L.marking.σ → D.S.ComparedPowers ⟨_,W,hw⟩

theorem InducedComparisons.curvesAndHigher (h : InducedComparisons) : InducedCurveAndHigherComparisons :=
  fun B r V hp _ => h B r V hp

theorem InducedCurveAndHigherComparisons.faithful (h : InducedCurveAndHigherComparisons) : CurveAndHigherComparisons := by
  intro B r V hp hd hr ha hm
  obtain ⟨_,_,_,L,F,hf,hc⟩ := h B r V hp hd hr ha hm
  exact L.exists_realization F hf (fun S W => S.ComparedPowers W) hc

theorem atypicalLocus_of_induced_curves_and_higher
    (hr : InducedCurveAndHigherComparisons) (hg : HigherPeriodGeometry) : AtypicalLocusConjecture :=
  atypicalLocus_of_curves_and_higher hr.faithful hg

end ZilberPink.Coordinates
