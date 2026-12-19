import ZilberPink.CurveBoundaryImage
import ZilberPink.AAGSurjectiveCurve
import ZilberPink.UFImageDimension
import ZilberPink.Curve

/-!
# A finite family of boundary charts on every smooth curve

A locally closed embedded projected curve has dimension one.
Its complement in an irreducible curve is therefore finite.
No smooth compactification is required.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- Finitely many analytic charts with coordinate divisors
cover the base using their smaller parameter sets. -/
def HasBoundaryAtlas : Prop :=
  ∃ C : Finset M.BoundaryChart, ∀ y, ∃ D ∈ C, y ∈ D.covered

theorem hasBoundaryAtlas_of_compact (hs : M.Smooth) (hk : M.ClassicallyCompact) : M.HasBoundaryAtlas := by
  haveI := M.compactSpace_points_iff.mpr hk
  exact exists_boundary_cover_of_omitted hs (f := id) IsInducing.id isClosed_closure.isCompact
    fun t _ h => (h ⟨t,rfl⟩).elim

theorem SurjectiveCurve.cofinite_of_embedding (A : M.SurjectiveCurve) (hd : sdim (whole X) ≤ 1)
    (hi : Function.Injective A.f) (hl : IsLocallyClosed (range A.f)) : (range A.f)ᶜ.Finite := by
  letI := M.t1
  letI := M.noetherian
  have he : A.regular.imageClosure (whole A.C.X) = whole X := by
    by_contra hn
    have ht := sdim_strictMono (M.height_lt_top _) (lt_of_le_of_ne (le_whole _) hn)
    rw [A.regular.sdim_imageClosure_eq_of_injOn _ hi.injOn] at ht
    have hr : sdim (whole A.C.X) = 1 := by simp only [sdim,← A.proj.smooth.eq_height,Nat.cast_one]
    omega
  have hc := congrArg (fun Z : Subvariety X => (Z : Set X)) he
  change closure (A.f '' univ) = univ at hc
  rw [image_univ] at hc
  have ho := hl.isOpen_coborder
  rw [coborder_eq_union_closure_compl,hc,compl_univ,union_empty] at ho
  have hn : (range A.f)ᶜ ≠ univ := fun h => (h.ge (mem_univ _)) (mem_range_self (A.C.M.value A.w))
  have hinj : Function.Injective (ZilberPink.point : X → Subvariety X) := by
    intro x y h
    exact singleton_injective (congrArg (fun Z : Subvariety X => (Z : Set X)) h)
  exact ((finite_inside_curve (M.height_lt_top _) hd ho.isClosed_compl hn).preimage hinj.injOn).subset
    (fun _ hx => singleton_subset_iff.mpr hx)

theorem hasBoundaryAtlas_of_curve (hs : M.Smooth) (hd : sdim (whole X) ≤ 1) : M.HasBoundaryAtlas := by
  classical
  rcases subsingleton_or_nontrivial X with hx | hx
  · letI := hx
    obtain ⟨C,hC⟩ := exists_boundary_cover_of_finite hs (finite_univ : (univ : Set X).Finite)
    exact ⟨C,fun y => hC y (mem_univ _)⟩
  letI := hx
  obtain ⟨A,hi,hl,_⟩ := M.exists_embedded_surjective_curve hs
  obtain ⟨C,hC⟩ := A.proj.exists_boundary_cover_image A.regular hs
  obtain ⟨E,hE⟩ := exists_boundary_cover_of_finite hs (SurjectiveCurve.cofinite_of_embedding M A hd hi.injective hl)
  refine ⟨C ∪ E,fun y => ?_⟩
  by_cases hy : y ∈ range A.f
  · obtain ⟨x,rfl⟩ := hy
    obtain ⟨D,hD,h⟩ := hC x
    exact ⟨D,Finset.mem_union_left _ hD,h⟩
  obtain ⟨D,hD,h⟩ := hE y hy
  exact ⟨D,Finset.mem_union_right _ hD,h⟩

end
end ZilberPink.Coordinates.ProjectiveModel
