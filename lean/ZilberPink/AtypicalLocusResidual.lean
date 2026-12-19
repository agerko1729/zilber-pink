import ZilberPink.PeriodFactorComparison
import ZilberPink.MultisectionArithmetic
import ZilberPink.DivisorGeometryPullback

/-!
# Separating general arithmetic realization, estimates on powers and boundary geometry
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Existence of one dominant stable target to which the moving
system can descend up to a comparison of representations. -/
def ModelObj.HasDominantTarget (A : ModelObj) {r : ℕ} (V : Variation A.M r) : Prop :=
  ∃ (B : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f) (z : A.X),
    B.M.StableOverAlgebraics ∧ DenseRange f ∧ V.FiniteKernelImage hf z

theorem ModelObj.HasDominantTarget.realization {A : ModelObj} {r : ℕ} {V : Variation A.M r}
    (h : A.HasDominantTarget V) : Nonempty (V.MovingLoopRealization A.smooth) := by
  obtain ⟨B,f,hf,z,hB,hd,hk⟩ := h
  obtain ⟨R,_⟩ := hk.exists_realization hf hB hd
  exact ⟨R⟩

def RemainingRealizations : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r),
    (∀ z, Nonempty (FaithfulSpread B z)) →
    (sdim (whole B.X) = 1 ∧ V.data.p (whole B.X) = 1 ∨ 2 ≤ V.data.p (whole B.X)) →
    4 ≤ r → 2 ≤ V.data.a (whole B.X) → (∀ z, 4 ≤ V.monodromyDimension z) →
    ¬ B.HasDominantTarget V → Nonempty (V.MovingLoopRealization B.smooth)

def ArithmeticPowerComparisons : Prop :=
  ∀ (B : ModelObj) (W : WeightedVariation B.M 0), B.M.StableOverAlgebraics → B.ComparedPowers W

theorem RemainingRealizations.compare (hr : RemainingRealizations) (hp : ArithmeticPowerComparisons) :
    CurveAndHigherComparisons := by
  intro B r V hB hd hv ha hm
  have h : Nonempty (V.MovingLoopRealization B.smooth) := by
    by_cases hc : B.HasDominantTarget V
    · exact hc.realization
    exact hr B r V hB hd hv ha hm hc
  obtain ⟨R⟩ := h
  exact ⟨R,hp R.B R.W R.stable⟩

/-- Only the powers of the chosen realizations need to be compared here. -/
theorem atypicalLocus_of_comparison_and_boundary
    (hc : CurveAndHigherComparisons) (hg : HigherGeometryBeyondFiniteBoundary) :
    AtypicalLocusConjecture :=
  atypicalLocus_of_curves_and_higher hc (higherPeriodGeometry_iff_beyond_finite_boundary.mpr hg)

/-- A separate arithmetic estimate on all stable weight-zero systems allows
the realization test to exclude those treated by a dominant morphism. -/
theorem atypicalLocus_of_remaining_inputs
    (hr : RemainingRealizations) (hp : ArithmeticPowerComparisons) (hg : HigherGeometryBeyondFiniteBoundary) :
    AtypicalLocusConjecture :=
  atypicalLocus_of_comparison_and_boundary (hr.compare hp) hg

end
end ZilberPink.Coordinates
