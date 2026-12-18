import Mathlib.Order.Preorder.Finite
import ZilberPink.Cover
import ZilberPink.SpecialComponent

/-!
# Components of invariant closed sets

Under a family of homeomorphisms preserving a closed set on a
Noetherian space, each of its irreducible components has finite
orbit. No bound on the dimension of the space is required.
-/

namespace ZilberPink

open Set TopologicalSpace

variable {X : Type} [TopologicalSpace X] {A : Set X} {Z : Subvariety X}

theorem exists_maximal_inside [NoetherianSpace X] (hA : IsClosed A) (hz : Z ∈ inside A) :
    ∃ Y ∈ maximalMembers (inside A), Z ≤ Y := by
  classical
  obtain ⟨S, hs, hcl, hir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hA
  have cover (W : Subvariety X) (hw : W ∈ inside A) :
      ∃ Y ∈ S, (W : Set X) ⊆ Y := by
    have hu : (W : Set X) ⊆ ⋃₀ (hs.toFinset : Set (Set X)) := by
      rw [hs.coe_toFinset, ← he]
      exact hw
    obtain ⟨Y, hY, hle⟩ := isIrreducible_iff_sUnion_isClosed.mp W.isIrreducible hs.toFinset
      (fun Y h => hcl Y (hs.mem_toFinset.mp h)) hu
    exact ⟨Y, hs.mem_toFinset.mp hY, hle⟩
  let T := {Y ∈ S | (Z : Set X) ⊆ Y}
  have ht : T.Nonempty := cover Z hz
  obtain ⟨Y, ⟨hy, hzy⟩, hm⟩ := (hs.subset (show T ⊆ S from fun _ h => h.1)).exists_maximal ht
  let B : Subvariety X := ⟨Y, hir Y hy, hcl Y hy⟩
  refine ⟨B, ⟨he.symm ▸ subset_sUnion_of_mem hy, ?_⟩, hzy⟩
  intro W hw hlt
  obtain ⟨C, hC, hwc⟩ := cover W hw
  have hyc : Y ⊆ C := (show Y ⊆ (W : Set X) from hlt.le).trans hwc
  exact hlt.not_ge (hwc.trans (hm ⟨hC, hzy.trans hyc⟩ hyc))

theorem maximal_inside_homeomorph (e : X ≃ₜ X) (he : e '' A = A)
    (hZ : Z ∈ maximalMembers (inside A)) :
    Cover.q e e.continuous e.isClosedMap Z ∈ maximalMembers (inside A) := by
  refine ⟨(image_mono hZ.1).trans he.subset, ?_⟩
  intro W hw hlt
  let B := Cover.q e.symm e.symm.continuous e.symm.isClosedMap W
  have hB : B ∈ inside A := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := he.symm.subset (hw hy)
    simpa using hx
  apply hZ.2 B hB
  refine lt_of_le_of_ne ?_ ?_
  · intro x hx
    exact ⟨e x, hlt.le ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  · intro h
    apply hlt.not_ge
    intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [h]
    exact ⟨y, hy, rfl⟩

theorem finite_component_orbit [NoetherianSpace X] {I : Type*} (f : I → X ≃ₜ X)
    (hA : IsClosed A) (hf : ∀ i, f i '' A = A) (hZ : Z ∈ maximalMembers (inside A)) :
    (range (fun i => f i '' (Z : Set X))).Finite := by
  apply ((finite_maximalMembers_inside hA).image (fun W : Subvariety X => (W : Set X))).subset
  rintro _ ⟨i, rfl⟩
  exact ⟨_, maximal_inside_homeomorph (f i) (hf i) hZ, rfl⟩

end ZilberPink
