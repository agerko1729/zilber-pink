import ZilberPink.HorizontalJetFiniteness
import ZilberPink.AtypicalLocusComparison

/-!
# Jet tests on ordinary external powers

In the reduction it suffices to test powers of the chosen
arithmetic realization. The polynomial height exponent
can depend on the power and the arithmetic closed input.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set

variable {B : ModelObj} {w : ℤ} {W : WeightedVariation B.M w}

def DropJetPowers (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w) : Prop :=
  ∀ i : ℕ, let S := origin.power B i
    let V := (origin.joint B W i).V
    ∀ A, Chow.DefinedOverAlgebraics S.M.chow A →
      V.HasDropJetPatches A ∧ V.OptimalHeightBound A ∧ S.OptimalBoundaryComparison V A

theorem MeasuredPowers.dropJetPowers (h : B.MeasuredPowers W) (hB : B.M.StableOverAlgebraics) :
    B.DropJetPowers W := by
  intro i S V A _
  have hS := origin.power_stable B origin_stable hB i
  obtain ⟨hm,hb⟩ := h i
  have hjet := hm.jetEstimates S.smooth hS
  obtain ⟨N,hN⟩ := hjet.height
  refine ⟨(hjet.hasDropJetPatches S.smooth hS).mono (subset_univ A),⟨N,fun Z hZ => hN Z hZ.1.2⟩,?_⟩
  have hf : S.BoundaryComparison V univ := by
    by_cases hk : S.M.ClassicallyCompact
    · haveI := S.M.compactSpace_points_iff.mpr hk
      exact S.boundaryComparison_of_compact V univ isCompact_univ
    exact (hb hk).boundary
  exact (hf.mono (subset_univ A)).optimal

theorem DropJetPowers.descend (h : B.DropJetPowers W) (hB : B.M.StableOverAlgebraics) (i : ℕ) :
    (origin.joint B W i).V.ArithmeticOptimaDescend := by
  intro A hA
  obtain ⟨hj,hh,hb⟩ := h i A hA
  exact finite_descent_of_drop_jets (origin.power_stable B origin_stable hB i) hA hj hh hb

theorem DropJetPowers.finite (h : B.DropJetPowers W) (hB : B.M.StableOverAlgebraics) :
    B.OrdinaryPowerFinite W := fun i A hA => (h.descend hB i A hA).1

end ZilberPink.Coordinates.ModelObj
