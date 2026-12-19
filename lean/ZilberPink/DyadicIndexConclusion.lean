import ZilberPink.DyadicIndexMarkers
import ZilberPink.DyadicIndexCompact
import ZilberPink.DyadicIndexBoundary
import ZilberPink.ABAArithmetic

/-!
# Comparison on ordinary powers

The abstract height comparison is equivalent to polynomial
marked height. If the base is compact, or if the stable
powers have finite boundary covers, intrinsic estimates also
suffice. The other measurements remain part of both tests.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set
noncomputable section

variable (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)

theorem comparedPowers_iff_marked_height :
    B.ComparedPowers W ↔ ∀ i : ℕ, let S := origin.power B i
      let V := (origin.joint B W i).V
      V.PolynomialMarkedHeight ∧ V.MeasuredPatches ∧ (¬S.M.ClassicallyCompact → S.SectorComparison V univ) := by
  unfold ComparedPowers
  simp only [Variation.hasHeightComparison_iff_marked_height]

theorem comparedPowers_iff_localGroup : B.ComparedPowers W ↔ B.LocalGroupPowers W := by
  unfold ComparedPowers LocalGroupPowers
  simp only [Variation.hasHeightComparison_iff_detection,Variation.hasHeightDetection_iff_localGroup]

theorem comparedPowers_iff_measured_of_compact (hk : B.M.ClassicallyCompact) :
    B.ComparedPowers W ↔ B.MeasuredPowers W := by
  rw [B.comparedPowers_iff_localGroup W]
  refine ⟨LocalGroupPowers.measured,fun h i => ?_⟩
  obtain ⟨hm,he⟩ := h i
  let S := origin.power B i
  let V := (origin.joint B W i).V
  have hc : S.M.ClassicallyCompact := origin.power_compact B (Ambient.projective 1).classicallyCompact hk i
  exact ⟨(V.hasLocalGroupDetection_iff_compact S.smooth hc).mpr hm.height,hm.patch,he⟩

theorem comparedPowers_iff_measured_of_boundary (hB : B.M.StableOverAlgebraics)
    (hC : ∀ i : ℕ, ∃ C : Finset (origin.power B i).M.BoundaryChart, ∀ y, ∃ D ∈ C, y ∈ D.covered) :
    B.ComparedPowers W ↔ B.MeasuredPowers W := by
  rw [B.comparedPowers_iff_localGroup W]
  refine ⟨LocalGroupPowers.measured,fun h i => ?_⟩
  obtain ⟨hm,he⟩ := h i
  let S := origin.power B i
  let V := (origin.joint B W i).V
  obtain ⟨C,hc⟩ := hC i
  have hs : S.M.StableOverAlgebraics := origin.power_stable B origin_stable hB i
  exact ⟨(V.hasLocalGroupDetection_iff_boundary S.smooth hs C hc).mpr hm.height,hm.patch,he⟩

end
end ZilberPink.Coordinates.ModelObj
