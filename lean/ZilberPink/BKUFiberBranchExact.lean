import ZilberPink.BKUFiberBranchGeneric
import ZilberPink.PeriodRationalCofinite

/-!
# Exact slice comparison including the dominant curves

A generic vertical slice sees the horizontal dropping fibers
and the intersections with the dominant dropping curves.
The same description holds with the axes exchanged.
-/

namespace ZilberPink.Coordinates

open AffineLine DualLie Set
noncomputable section
variable {P Q : Finset ℂ}

namespace Variation
open FiberBranch
variable {r : ℕ} (U : Variation ((model P).segre (model Q)) r)

theorem mem_locus_curveLosses (x : Space P) (y : Space Q) :
    ProjectiveModel.Product.mk x y ∈ locus U.curveLosses ↔
      x ∈ U.verticalLosses ∨ y ∈ U.horizontalLosses ∨ ProjectiveModel.Product.mk x y ∈ locus U.dominatingLosses := by
  constructor
  · intro h
    obtain ⟨Y,hY,hz⟩ := mem_iUnion₂.mp h
    rw [curveLosses_eq] at hY
    rcases hY with (⟨v,hv,rfl⟩ | ⟨w,hw,rfl⟩) | hd
    · exact .inl ((show x = v from hz.1).symm ▸ hv)
    · exact .inr (.inl ((show y = w from hz.2).symm ▸ hw))
    exact .inr (.inr (mem_iUnion₂.mpr ⟨Y,hd,hz⟩))
  rintro (h | h | h)
  · exact mem_iUnion₂.mpr ⟨vertical Q x,⟨dim_vertical Q x,h⟩,rfl,mem_univ _⟩
  · exact mem_iUnion₂.mpr ⟨horizontal P y,⟨dim_horizontal P y,h⟩,mem_univ _,rfl⟩
  obtain ⟨Y,hY,hz⟩ := mem_iUnion₂.mp h
  exact mem_iUnion₂.mpr ⟨Y,U.dominatingLosses_subset hY,hz⟩

variable {U} {x : Space P} {y : Space Q}

theorem GenericSlices.vertical_eq (h : U.GenericSlices x y) :
    (U.verticalSlice x).exceptionalPoints =
      U.horizontalLosses ∪ (ProjectiveModel.Product.mk x) ⁻¹' locus U.dominatingLosses := by
  have hn : x ∉ U.verticalLosses := by
    change ¬ U.data.a (vertical Q x) + 2 ≤ U.data.a (whole _)
    rw [← U.verticalSlice_rank x,h.1.1]
    omega
  rw [h.points.1]
  ext t
  simp only [mem_preimage,mem_locus_curveLosses,hn,false_or,mem_union]

theorem GenericSlices.horizontal_eq (h : U.GenericSlices x y) :
    (U.horizontalSlice y).exceptionalPoints =
      U.verticalLosses ∪ (fun t => ProjectiveModel.Product.mk t y) ⁻¹' locus U.dominatingLosses := by
  have hn : y ∉ U.horizontalLosses := by
    change ¬ U.data.a (horizontal P y) + 2 ≤ U.data.a (whole _)
    rw [← U.horizontalSlice_rank y,h.1.2]
    omega
  rw [h.points.2]
  ext t
  simp only [mem_preimage,mem_locus_curveLosses,hn,false_or,mem_union]

private theorem finite_closed_exceptional {T : Finset ℂ} (V : Variation (model T) r)
    {S : Set (Space T)} (hs : IsClosed S) (he : S ⊆ V.exceptionalPoints) : S.Finite := by
  apply (model T).finite_proper_curve (sdim_whole T).le hs (subset_univ _)
  obtain ⟨z,hz,h⟩ := (V.domain_isGreatest (whole _)).1
  intro hk
  have hh : V.pointOrbitRank z + 2 ≤ V.data.a (whole _) := he (hk hz)
  omega

theorem FullSlices.intersections_finite (h : U.FullSlices x y)
    {C : Set (Subvariety (Plane P Q))} (hc : C.Finite) (hs : C ⊆ U.curveLosses) :
    ((ProjectiveModel.Product.mk x) ⁻¹' locus C).Finite ∧
    ((fun t => ProjectiveModel.Product.mk t y) ⁻¹' locus C).Finite := by
  have hd : IsClosed (locus C) := hc.isClosed_biUnion (fun Y _ => Y.isClosed)
  have hu : locus C ⊆ U.exceptionalPoints := by
    intro z hz
    obtain ⟨Y,hY,hz'⟩ := mem_iUnion₂.mp hz
    exact U.locus_curveLosses_subset (mem_iUnion₂.mpr ⟨Y,hs hY,hz'⟩)
  refine ⟨finite_closed_exceptional (U.verticalSlice x)
    (hd.preimage ((model P).regular_mk_left (model Q) x).continuous) ?_,
    finite_closed_exceptional (U.horizontalSlice y)
    (hd.preimage ((model P).regular_mk_right (model Q) y).continuous) ?_⟩
  · rw [h.vertical_points]; exact preimage_mono hu
  rw [h.horizontal_points]; exact preimage_mono hu

end Variation
end
end ZilberPink.Coordinates
