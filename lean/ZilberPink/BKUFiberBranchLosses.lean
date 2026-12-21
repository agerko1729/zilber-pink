import ZilberPink.BKUFiberBranch

/-! Decomposing the curves of orbit loss at least two by their projections. -/

namespace ZilberPink.Coordinates

open AffineLine DualLie Set
noncomputable section
variable {P Q : Finset ℂ}

namespace Variation
open FiberBranch
variable {r : ℕ} (U : Variation ((model P).segre (model Q)) r)

def curveLosses : Set (Subvariety (Plane P Q)) :=
  {Y | sdim Y = 1 ∧ U.data.a Y + 2 ≤ U.data.a (whole _)}

def dominatingLosses : Set (Subvariety (Plane P Q)) :=
  {Y | ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P) ∧
       ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q) ∧
       U.data.a Y + 2 ≤ U.data.a (whole _)}

def verticalLosses : Set (Space P) := {x | U.data.a (vertical Q x) + 2 ≤ U.data.a (whole _)}

def horizontalLosses : Set (Space Q) := {y | U.data.a (horizontal P y) + 2 ≤ U.data.a (whole _)}

theorem dominatingLosses_subset : U.dominatingLosses ⊆ U.curveLosses := by
  rintro Y ⟨h,_,hr⟩
  have hn : Y ≠ whole ((model P).Product (model Q)) := by rintro rfl; omega
  have hl := ((model P).regular_fst (model Q)).sdim_imageClosure_le Y
  rw [h,sdim_whole] at hl
  have hu := sdim_strictMono ((model P).smooth_segre (model Q) (smooth P) (smooth Q)).1
    (lt_of_le_of_ne (le_whole Y) hn)
  rw [dim_plane] at hu
  exact ⟨by omega,hr⟩

theorem curveLosses_eq : U.curveLosses =
    vertical Q '' U.verticalLosses ∪ horizontal P '' U.horizontalLosses ∪ U.dominatingLosses := by
  ext Y
  constructor
  · rintro ⟨hd,hr⟩
    rcases classify hd with ⟨x,rfl⟩ | ⟨y,rfl⟩ | ⟨h,k⟩
    · exact .inl (.inl ⟨x,hr,rfl⟩)
    · exact .inl (.inr ⟨y,hr,rfl⟩)
    exact .inr ⟨h,k,hr⟩
  rintro ((⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩) | h)
  · exact ⟨dim_vertical Q x,hx⟩
  · exact ⟨dim_horizontal P y,hy⟩
  exact U.dominatingLosses_subset h

theorem locus_curveLosses_subset : locus U.curveLosses ⊆ U.exceptionalPoints := by
  intro z hz
  obtain ⟨Y,⟨_,hY⟩,hz⟩ := mem_iUnion₂.mp hz
  exact (add_le_add_left ((U.domain_isGreatest Y).2 ⟨z,hz,rfl⟩) 2).trans hY

def FullSlices (x : Space P) (y : Space Q) : Prop :=
  (U.verticalSlice x).data.a (whole _) = U.data.a (whole _) ∧
  (U.horizontalSlice y).data.a (whole _) = U.data.a (whole _)

def FiniteSlices : Prop :=
  ∃ (x : Space P) (y : Space Q), U.FullSlices x y ∧
    (U.verticalSlice x).exceptionalPoints.Finite ∧ (U.horizontalSlice y).exceptionalPoints.Finite

variable {U} {x : Space P} {y : Space Q}

theorem fullSlices_of_max (h : U.pointOrbitRank ⟨x,y⟩ = U.data.a (whole _)) : U.FullSlices x y := by
  rw [FullSlices,verticalSlice_rank,horizontalSlice_rank]
  exact ⟨le_antisymm (U.domain_mono (le_whole _)) ((U.domain_isGreatest _).2 ⟨⟨x,y⟩,⟨rfl,mem_univ _⟩,h⟩),
    le_antisymm (U.domain_mono (le_whole _)) ((U.domain_isGreatest _).2 ⟨⟨x,y⟩,⟨mem_univ _,rfl⟩,h⟩)⟩

theorem FullSlices.vertical_points (h : U.FullSlices x y) :
    (U.verticalSlice x).exceptionalPoints = (ProjectiveModel.Product.mk x) ⁻¹' U.exceptionalPoints := by
  unfold exceptionalPoints
  rw [h.1]
  rfl

theorem FullSlices.horizontal_points (h : U.FullSlices x y) :
    (U.horizontalSlice y).exceptionalPoints = (fun t => ProjectiveModel.Product.mk t y) ⁻¹' U.exceptionalPoints := by
  unfold exceptionalPoints
  rw [h.2]
  rfl

theorem FullSlices.includes (h : U.FullSlices x y) :
    U.horizontalLosses ⊆ (U.verticalSlice x).exceptionalPoints ∧
    U.verticalLosses ⊆ (U.horizontalSlice y).exceptionalPoints := by
  rw [h.vertical_points,h.horizontal_points]
  refine ⟨fun t ht => U.locus_curveLosses_subset ?_,fun t ht => U.locus_curveLosses_subset ?_⟩
  · exact mem_iUnion₂.mpr ⟨horizontal P t,⟨dim_horizontal P t,ht⟩,mem_univ _,rfl⟩
  exact mem_iUnion₂.mpr ⟨vertical Q t,⟨dim_vertical Q t,ht⟩,rfl,mem_univ _⟩

theorem FiniteSlices.curves_finite (h : U.FiniteSlices) (hd : U.dominatingLosses.Finite) :
    U.curveLosses.Finite := by
  obtain ⟨x,y,hr,hx,hy⟩ := h
  rw [curveLosses_eq]
  exact (((hy.subset hr.includes.2).image _).union ((hx.subset hr.includes.1).image _)).union hd

end Variation
end
end ZilberPink.Coordinates
