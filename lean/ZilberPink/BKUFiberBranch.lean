import ZilberPink.BKUDualPlane
import ZilberPink.ACLPoints

/-! The two families of coordinate lines on a product of punctured lines. -/

namespace ZilberPink.Coordinates

open AffineLine DualLie Set
noncomputable section
variable {P Q : Finset ℂ}

namespace FiberBranch

def vertical (Q : Finset ℂ) (x : Space P) : Subvariety (Plane P Q) :=
  letI := (model P).t1
  (model P).productVariety (model Q) (ZilberPink.point x) (whole _)

def horizontal (P : Finset ℂ) (y : Space Q) : Subvariety (Plane P Q) :=
  letI := (model Q).t1
  (model P).productVariety (model Q) (whole _) (ZilberPink.point y)

theorem dim_plane (P Q : Finset ℂ) : sdim (whole (Plane P Q)) = 2 := by
  rw [← (model P).productVariety_whole (model Q),(model P).sdim_productVariety,sdim_whole,sdim_whole]
  rfl

theorem dim_vertical (Q : Finset ℂ) (x : Space P) : sdim (vertical Q x) = 1 := by
  rw [vertical,(model P).sdim_productVariety,(ClosedFamily.plane P).point_dim,sdim_whole,zero_add]

theorem dim_horizontal (P : Finset ℂ) (y : Space Q) : sdim (horizontal P y) = 1 := by
  rw [horizontal,(model P).sdim_productVariety,(ClosedFamily.plane Q).point_dim,sdim_whole,add_zero]

theorem classify {Y : Subvariety (Plane P Q)} (hd : sdim Y = 1) :
    (∃ x, Y = vertical Q x) ∨ (∃ y, Y = horizontal P y) ∨
      ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P) ∧
      ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q) := by
  letI := (model P).t1
  letI := (model Q).t1
  have hs := ((model P).smooth_segre (model Q) (smooth P) (smooth Q)).1
  by_cases hf : ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P)
  · by_cases hg : ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q)
    · exact .inr (.inr ⟨hf,hg⟩)
    obtain ⟨y,he⟩ := eq_point_of_lt_curve (smooth Q).1 (sdim_whole Q).le hg
    have hle : Y ≤ horizontal P y := by
      intro u hu
      have h : u.snd ∈ (((model P).regular_snd (model Q)).imageClosure Y : Set (Space Q)) := subset_closure ⟨u,hu,rfl⟩
      rw [he] at h
      exact ⟨mem_univ _,h⟩
    refine .inr (.inl ⟨y,?_⟩)
    by_contra hn
    have hl := sdim_strictMono hs (lt_of_le_of_ne hle hn)
    rw [hd,dim_horizontal] at hl
    exact lt_irrefl _ hl
  obtain ⟨x,he⟩ := eq_point_of_lt_curve (smooth P).1 (sdim_whole P).le hf
  have hle : Y ≤ vertical Q x := by
    intro u hu
    have h : u.fst ∈ (((model P).regular_fst (model Q)).imageClosure Y : Set (Space P)) := subset_closure ⟨u,hu,rfl⟩
    rw [he] at h
    exact ⟨h,mem_univ _⟩
  refine .inl ⟨x,?_⟩
  by_contra hn
  have hl := sdim_strictMono hs (lt_of_le_of_ne hle hn)
  rw [hd,dim_vertical] at hl
  exact lt_irrefl _ hl

end FiberBranch

namespace Variation
open FiberBranch
variable {r : ℕ} (U : Variation ((model P).segre (model Q)) r)

def verticalSlice (x : Space P) : Variation (model Q) r := U.pullback ((model P).regular_mk_left (model Q) x)

def horizontalSlice (y : Space Q) : Variation (model P) r := U.pullback ((model P).regular_mk_right (model Q) y)

theorem verticalSlice_rank (x : Space P) :
    (U.verticalSlice x).data.a (whole _) = U.data.a (vertical Q x) := by
  apply le_antisymm
  · obtain ⟨y,_,he⟩ := ((U.verticalSlice x).domain_isGreatest (whole _)).1
    exact (U.domain_isGreatest _).2 ⟨⟨x,y⟩,⟨rfl,mem_univ _⟩,he⟩
  obtain ⟨⟨z,y⟩,⟨hz,_⟩,he⟩ := (U.domain_isGreatest (vertical Q x)).1
  change z = x at hz
  subst z
  exact ((U.verticalSlice x).domain_isGreatest _).2 ⟨y,mem_univ _,he⟩

theorem horizontalSlice_rank (y : Space Q) :
    (U.horizontalSlice y).data.a (whole _) = U.data.a (horizontal P y) := by
  apply le_antisymm
  · obtain ⟨x,_,he⟩ := ((U.horizontalSlice y).domain_isGreatest (whole _)).1
    exact (U.domain_isGreatest _).2 ⟨⟨x,y⟩,⟨mem_univ _,rfl⟩,he⟩
  obtain ⟨⟨x,z⟩,⟨_,hz⟩,he⟩ := (U.domain_isGreatest (horizontal P y)).1
  change z = y at hz
  subst z
  exact ((U.horizontalSlice y).domain_isGreatest _).2 ⟨x,mem_univ _,he⟩

end Variation
end
end ZilberPink.Coordinates
