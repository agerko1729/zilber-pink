import ZilberPink.BKUFiberBranchExact
import ZilberPink.BKUCoupledFinite

/-!
# Reducing all dropping curves to points on two slices

For an external direct sum, the dominant curves of orbit
loss at least two are finite. On suitable full slices the
remaining curve problem is exactly a pair of point problems.
-/

namespace ZilberPink.Coordinates

open AffineLine DualLie Set
noncomputable section
variable {P Q : Finset ℂ}

namespace Variation
open FiberBranch
variable {r : ℕ} (U : Variation ((model P).segre (model Q)) r)

theorem curveLosses_finite_iff : U.curveLosses.Finite ↔ U.dominatingLosses.Finite ∧ U.FiniteSlices := by
  constructor
  · intro hf
    obtain ⟨x,y,h⟩ := U.exists_genericSlices
    refine ⟨hf.subset U.dominatingLosses_subset,x,y,h.1,?_⟩
    rw [h.points.1,h.points.2]
    exact h.1.intersections_finite hf Subset.rfl
  exact fun h => h.2.curves_finite h.1

theorem GenericSlices.finite_iff {U : Variation ((model P).segre (model Q)) r} {x : Space P} {y : Space Q}
    (h : U.GenericSlices x y) (hd : U.dominatingLosses.Finite) :
    ((U.verticalSlice x).exceptionalPoints.Finite ↔ U.horizontalLosses.Finite) ∧
    ((U.horizontalSlice y).exceptionalPoints.Finite ↔ U.verticalLosses.Finite) := by
  obtain ⟨hv,hh⟩ := h.1.intersections_finite hd U.dominatingLosses_subset
  rw [h.vertical_eq,h.horizontal_eq]
  exact ⟨⟨fun hf => hf.subset subset_union_left,fun hf => hf.union hv⟩,
    ⟨fun hf => hf.subset subset_union_left,fun hf => hf.union hh⟩⟩

variable {s : ℕ} (V : Variation (model P) r) (W : Variation (model Q) s) (hw : W.weight = V.weight)

theorem product_curves_finite_iff :
    (V.productSum W hw).curveLosses.Finite ↔ (V.productSum W hw).FiniteSlices :=
  (V.productSum W hw).curveLosses_finite_iff.trans (and_iff_right (V.coupled_finite W hw))

theorem product_curves_finite_of_slices
    (hv : ∀ x, ((V.productSum W hw).verticalSlice x).exceptionalPoints.Finite)
    (hh : ∀ y, ((V.productSum W hw).horizontalSlice y).exceptionalPoints.Finite) :
    (V.productSum W hw).curveLosses.Finite := by
  obtain ⟨x,y,h⟩ := (V.productSum W hw).exists_genericSlices
  exact (V.product_curves_finite_iff W hw).mpr ⟨x,y,h.1,hv x,hh y⟩

theorem product_curves_finite_iff_generic {x : Space P} {y : Space Q}
    (h : (V.productSum W hw).GenericSlices x y) :
    (V.productSum W hw).curveLosses.Finite ↔
      ((V.productSum W hw).verticalSlice x).exceptionalPoints.Finite ∧
      ((V.productSum W hw).horizontalSlice y).exceptionalPoints.Finite := by
  constructor
  · intro hf
    rw [h.points.1,h.points.2]
    exact h.1.intersections_finite hf Subset.rfl
  exact fun hf => (V.product_curves_finite_iff W hw).mpr ⟨x,y,h.1,hf⟩

end Variation
end
end ZilberPink.Coordinates
