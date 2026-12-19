import ZilberPink.GenericSliceFamilies
import ZilberPink.UFLocalComponents

/-!
# An irreducible subfamily of witnesses with varying parameter
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GenericSlice

open ProjectiveModel
variable {A B : ModelObj}

variable {β : Type} {H : Set A.X} {Z : Subvariety A.X}

theorem dense_in_component (hZ : Z ∈ maximalMembers (inside (closure H))) :
    (Z : Set A.X) ⊆ closure (H ∩ (Z : Set A.X)) := by
  letI := A.M.noetherian
  obtain ⟨E,hE,hn,hc⟩ := exists_component_isolation isClosed_closure hZ
  have hu : (Z : Set A.X) ⊆ closure (H ∩ (Z : Set A.X)) ∪ E := by
    refine hZ.1.trans (closure_minimal ?_ (isClosed_closure.union hE))
    intro x hx
    exact (hc (subset_closure hx)).imp_left (fun hz => subset_closure ⟨hx,hz⟩)
  by_contra he
  obtain ⟨x,hx,hx₁,hx₂⟩ := Z.isIrreducible.2 _ _ isClosed_closure.isOpen_compl hE.isOpen_compl
    (not_subset.mp he) (not_subset.mp hn)
  exact (hu hx).elim hx₁ hx₂

theorem varying_component (g : A.X → β) (h : (g '' H).Infinite) :
    ∃ Z : Subvariety A.X, (Z : Set A.X) ⊆ closure (H ∩ (Z : Set A.X)) ∧
      ¬ (g '' (Z : Set A.X)).Subsingleton := by
  letI := A.M.noetherian
  letI := A.M.t1
  let T := maximalMembers (inside (closure H))
  by_contra! hn
  have hf : (⋃ Z ∈ T, g '' (Z : Set A.X)).Finite :=
    (finite_maximalMembers_inside isClosed_closure).biUnion fun Z hZ =>
      (hn Z (dense_in_component hZ)).finite
  apply h (hf.subset ?_)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨Z,hZ,hle⟩ := exists_maximal_inside isClosed_closure
    (show ZilberPink.point x ∈ inside (closure H) from singleton_subset_iff.mpr (subset_closure hx))
  exact mem_iUnion₂.mpr ⟨Z,hZ,x,hle rfl,rfl⟩

end GenericSlice
end
end ZilberPink.Coordinates
