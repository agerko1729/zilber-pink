import ZilberPink.BKUFiberBranchLosses
import ZilberPink.GenericSlicePeriod
import ZilberPink.ArcResolutionDone

/-!
# Slice parameters avoiding exceptions off the dropping curves

A strict orbit loss on a surface extends to a proper special
subvariety with the same orbit dimension. Off the curves of
the given loss, these subvarieties must be points.
-/

namespace ZilberPink.Coordinates

open AffineLine DualLie Set
noncomputable section
variable {P Q : Finset ℂ}

namespace Variation
open FiberBranch
variable {r : ℕ} (U : Variation ((model P).segre (model Q)) r)

theorem countable_points_off_curveLosses : (U.exceptionalPoints \ locus U.curveLosses).Countable := by
  letI := ((model P).segre (model Q)).t1
  have hs := (model P).smooth_segre (model Q) (smooth P) (smooth Q)
  have hi : Function.Injective (ZilberPink.point : Plane P Q → Subvariety (Plane P Q)) :=
    fun _ _ he => singleton_injective (congrArg (fun Y : Subvariety (Plane P Q) => (Y : Set (Plane P Q))) he)
  apply ((U.countable_special_smooth hs (U.closedTransported hs)).preimage hi).mono
  rintro z ⟨hz,hn⟩
  obtain ⟨Y,hy,hz',he⟩ := U.exists_special_above hs.1 (ZilberPink.point z)
  have hr : U.data.a Y + 2 ≤ U.data.a (whole _) := by
    rw [← U.domain_eq_smooth hs hz' he.symm,U.domain_point]
    exact hz
  have hne : Y ≠ whole ((model P).Product (model Q)) := by rintro rfl; omega
  have hd := sdim_strictMono hs.1 (lt_of_le_of_ne (le_whole Y) hne)
  rw [dim_plane] at hd
  have he : ZilberPink.point z = Y := by
    by_contra hk
    have hu := sdim_strictMono hs.1 (lt_of_le_of_ne hz' hk)
    have h₀ : 0 ≤ sdim (ZilberPink.point z) := Int.natCast_nonneg _
    exact hn (mem_iUnion₂.mpr ⟨Y,⟨by omega,hr⟩,hz' rfl⟩)
  exact show ZilberPink.point z ∈ U.data.special from he.symm ▸ hy

def GenericSlices (x : Space P) (y : Space Q) : Prop :=
  U.FullSlices x y ∧ ∀ z ∈ U.exceptionalPoints \ locus U.curveLosses, z.fst ≠ x ∧ z.snd ≠ y

theorem exists_genericSlices : ∃ (x : Space P) (y : Space Q), U.GenericSlices x y := by
  let S := U.exceptionalPoints \ locus U.curveLosses
  let F := fun z : Plane P Q => (vertical Q z.fst : Set (Plane P Q))
  let G := fun z : Plane P Q => (horizontal P z.snd : Set (Plane P Q))
  have hc : S.Countable := U.countable_points_off_curveLosses
  have hp (Y : Subvariety (Plane P Q)) (hd : sdim Y = 1) : IsClosed (Y : Set (Plane P Q)) ∧ (Y : Set (Plane P Q)) ≠ univ := by
    refine ⟨Y.isClosed,fun he => ?_⟩
    have he' : Y = whole (Plane P Q) := le_antisymm (le_whole Y) he.ge
    rw [he',dim_plane] at hd
    omega
  obtain ⟨⟨x,y⟩,ha,hb⟩ := exists_max_outside_countable (A:=(ClosedFamily.plane P).product (ClosedFamily.plane Q))
    U (F '' S ∪ G '' S) ((hc.image F).union (hc.image G)) (by
      rintro _ (⟨z,_,rfl⟩ | ⟨z,_,rfl⟩)
      · exact hp _ (dim_vertical Q z.fst)
      exact hp _ (dim_horizontal P z.snd))
  refine ⟨x,y,fullSlices_of_max hb,fun z hz => ⟨?_,?_⟩⟩
  · exact fun he => ha ⟨_,.inl ⟨z,hz,rfl⟩,he.symm,mem_univ _⟩
  exact fun he => ha ⟨_,.inr ⟨z,hz,rfl⟩,mem_univ _,he.symm⟩

variable {U} {x : Space P} {y : Space Q}

theorem GenericSlices.points (h : U.GenericSlices x y) :
    (U.verticalSlice x).exceptionalPoints = (ProjectiveModel.Product.mk x) ⁻¹' locus U.curveLosses ∧
    (U.horizontalSlice y).exceptionalPoints = (fun t => ProjectiveModel.Product.mk t y) ⁻¹' locus U.curveLosses := by
  rw [h.1.vertical_points,h.1.horizontal_points]
  refine ⟨Subset.antisymm ?_ (preimage_mono U.locus_curveLosses_subset),
    Subset.antisymm ?_ (preimage_mono U.locus_curveLosses_subset)⟩
  · intro t ht
    by_contra hn
    exact (h.2 ⟨x,t⟩ ⟨ht,hn⟩).1 rfl
  intro t ht
  by_contra hn
  exact (h.2 ⟨t,y⟩ ⟨ht,hn⟩).2 rfl

end Variation
end
end ZilberPink.Coordinates
