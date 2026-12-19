import ZilberPink.ZERadial

/-!
# Geometry shared by finite and infinite ends
-/

namespace ZilberPink.Energy.Hermitian.EndAngle

open Set

variable {p : ℂ} {U : Set ℂ} {R : ℝ}

structure Geometry (p : ℂ) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  avoids : p ∉ U
  simple : ∀ {K}, Radial K → IsSimplyConnected (piece U p K)

theorem finite_geometry (p : ℂ) (hr : 0 < R) : Geometry p (finiteEnd p R) where
  isOpen := (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  avoids := by simp [finiteEnd]
  simple h := h.simple_finite hr

theorem infinity_geometry (hr : 0 < R) : Geometry 0 (infinityEnd R) where
  isOpen := isOpen_lt continuous_const continuous_norm
  avoids := by simp [infinityEnd,not_lt.mpr hr.le]
  simple h := h.simple_infinity hr

theorem Geometry.cover (h : Geometry p U) : piece U p (sector 1) ∪ piece U p (sector (-1)) = U := by
  refine Subset.antisymm (union_subset (fun _ hx => hx.1) (fun _ hx => hx.1)) fun z hz => ?_
  have he : z - p ≠ 0 := sub_ne_zero.mpr (fun he => h.avoids (he ▸ hz))
  exact (sectors he).imp (fun hk => ⟨hz,hk⟩) (fun hk => ⟨hz,hk⟩)

theorem piece_overlap : piece U p (sector 1) ∩ piece U p (sector (-1)) =
    piece U p (lobe 1) ∪ piece U p (lobe (-1)) := by
  ext z
  have he := Set.ext_iff.mp overlaps (z-p)
  simp only [mem_inter_iff,mem_union] at he
  simp only [mem_inter_iff,mem_union,piece,mem_setOf_eq]
  tauto

theorem lobe_subset {s : ℝ} (hs : s = 1 ∨ s = -1) :
    piece U p (lobe s) ⊆ piece U p (sector 1) ∩ piece U p (sector (-1)) := by
  rw [piece_overlap]
  rcases hs with rfl | rfl
  · exact subset_union_left
  exact subset_union_right

end ZilberPink.Energy.Hermitian.EndAngle
