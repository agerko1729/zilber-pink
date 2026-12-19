import ZilberPink.ABPDescent
import ZilberPink.ProjectiveConnected

/-!
# A classically clopen test on a projective model is algebraic
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open TopologicalSpace Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

theorem isClosed_of_near_iff (M : ProjectiveModel X n) {A : Set X}
    (h : ∀ x, M.Near x (fun y => y ∈ A ↔ x ∈ A)) : IsClosed A := by
  letI := M.noetherian
  obtain ⟨S,hS,hcl,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (isClosed_univ : IsClosed (univ : Set X))
  have hA : IsClopen (M.value ⁻¹' A) := (M.isClopen_points_iff _).mpr h
  let F := {B ∈ S | B ⊆ A}
  have hF : F.Finite := hS.subset fun _ hx => hx.1
  have eq : A = ⋃ B ∈ F, B := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun B hB => hB.2)
    intro x hx
    obtain ⟨B,hB,hx'⟩ := mem_sUnion.mp (he ▸ mem_univ x)
    let Y : Subvariety X := ⟨B,hir B hB,hcl B hB⟩
    have hY := (M.isPreconnected_subvariety Y).subset_isClopen hA ⟨M.point x,hx',hx⟩
    exact mem_iUnion₂.mpr ⟨B,⟨hB,fun t ht => @hY (M.point t) ht⟩,hx'⟩
  rw [eq]
  exact hF.isClosed_biUnion fun B hB => hcl B hB.1

end
end ZilberPink.Coordinates.ProjectiveModel
