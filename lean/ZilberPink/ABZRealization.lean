import ZilberPink.ABZPowers
import ZilberPink.ABREstimate

/-!
# Testing ordinary powers on a chosen arithmetic realization

The realization and the estimates may be obtained together.
The map from the cover to the stable base need not be
arithmetic. The theorem remains conditional on existence of
these systems with the stated estimates and on geometry.
-/

namespace ZilberPink.Coordinates

open ModelObj

def FullLiePowerRealizations : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (W : WeightedVariation M 0) (z : X),
    W.V.FullMonodromyLie hs z → 4 ≤ W.r → 2 ≤ W.V.data.a (whole X) →
      ∃ R : W.RepresentedOnCover, R.B.OrdinaryPowerFinite R.W

theorem fullLieArithmetic_iff_powers : FullLieArithmetic ↔ FullLiePowerRealizations := by
  constructor
  · intro h X _ _ n M hs W z hw hr hd
    obtain ⟨R,hR⟩ := h X n M hs W z hw hr hd
    exact ⟨R,(R.B.arithmeticJointFinite_iff_powers R.W R.stable).mp hR⟩
  intro h X _ _ n M hs W z hw hr hd
  obtain ⟨R,hR⟩ := h X n M hs W z hw hr hd
  exact ⟨R,(R.B.arithmeticJointFinite_iff_powers R.W R.stable).mpr hR⟩

theorem arithmeticFiniteness_of_powers (hr : FullLiePowerRealizations) (hg : NoncompactGeometry) :
    ArithmeticFiniteness := arithmeticFiniteness_of_fullMonodromy (fullLieArithmetic_iff_powers.mpr hr) hg

def ModelObj.MeasuredPowers (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w) : Prop :=
  ∀ i : ℕ, let S := origin.power B i
    let V := (origin.joint B W i).V
    V.MeasurementEstimates ∧ (¬S.M.ClassicallyCompact → S.SectorComparison V Set.univ)

theorem ModelObj.MeasuredPowers.descend {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}
    (h : B.MeasuredPowers W) (hB : B.M.StableOverAlgebraics) (i : ℕ) :
    (origin.joint B W i).V.ArithmeticOptimaDescend := by
  let S := origin.power B i
  let V := (origin.joint B W i).V
  have hS := origin.power_stable B origin_stable hB i
  obtain ⟨hm,hb⟩ := h i
  have hi := (hm.jetEstimates S.smooth hS).interior S.smooth hS
  have hf : S.BoundaryComparison V Set.univ := by
    by_cases hk : S.M.ClassicallyCompact
    · haveI := S.M.compactSpace_points_iff.mpr hk
      exact S.boundaryComparison_of_compact V Set.univ isCompact_univ
    exact (hb hk).boundary
  intro A hA
  exact (hf.mono (Set.subset_univ A)).finite_descent hS hA
    (hi.displaced S.smooth hS A) (hi.height.mono (Set.subset_univ A))

def MeasuredRealizations : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth) (W : WeightedVariation M 0) (z : X),
    W.V.FullMonodromyLie hs z → 4 ≤ W.r → 2 ≤ W.V.data.a (whole X) →
      ∃ R : W.RepresentedOnCover, R.B.MeasuredPowers R.W

/-- Neither premise is proved for general integral variations. -/
theorem arithmeticFiniteness_of_measuredPowers (hr : MeasuredRealizations) (hg : NoncompactGeometry) :
    ArithmeticFiniteness := by
  apply arithmeticFiniteness_of_powers _ hg
  intro X _ _ n M hs W z hw hk ha
  obtain ⟨R,h⟩ := hr X n M hs W z hw hk ha
  exact ⟨R,fun i A hA => (h.descend R.stable i A hA).1⟩

end ZilberPink.Coordinates
