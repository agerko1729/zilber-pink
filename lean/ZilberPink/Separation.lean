import ZilberPink.Continuation
import ZilberPink.ProjectiveTopology

/-!
# Isolating special subvarieties by a rank bound

In a closed locus satisfying an upper bound on the point rank,
any component containing a special subvariety of that rank equals
the special subvariety. The remaining components form the excluded
closed set.
-/

namespace ZilberPink.Coordinates

open Set TopologicalSpace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- The closed locus need not be pure-dimensional or contain all of Z. -/
theorem Variation.separate_closed {Z : Subvariety X} (hs : Z ∈ V.data.special)
    {H : Set X} (hH : IsClosed H) (hg : ∀ x ∈ H, V.dimPointLie x ≤ V.data.g Z) :
    ∃ A : Set X, IsClosed A ∧ ¬ (Z : Set X) ⊆ A ∧ H ⊆ (Z : Set X) ∪ A := by
  classical
  letI := M.noetherian
  obtain ⟨S, hS, hc, hir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hH
  let T := {W ∈ S | ¬ (Z : Set X) ⊆ W}
  have hT : T.Finite := hS.subset (fun _ h => h.1)
  let A := ⋃₀ T
  have hcl : ∀ W ∈ hT.toFinset, IsClosed W :=
    fun W hW => hc W (hT.mem_toFinset.mp hW).1
  refine ⟨A, ?_, ?_, ?_⟩
  · change IsClosed (⋃₀ T)
    rw [Set.sUnion_eq_biUnion]
    exact hT.isClosed_biUnion (fun W hW => hc W hW.1)
  · intro h
    have hu : (Z : Set X) ⊆ ⋃₀ (hT.toFinset : Set (Set X)) := by
      rw [hT.coe_toFinset]
      exact h
    obtain ⟨W, hW, hz⟩ := isIrreducible_iff_sUnion_isClosed.mp Z.isIrreducible hT.toFinset hcl hu
    exact (hT.mem_toFinset.mp hW).2 hz
  · intro x hx
    obtain ⟨W, hw, hxW⟩ := he ▸ hx
    by_cases h : (Z : Set X) ⊆ W
    · left
      let Y : Subvariety X := ⟨W, hir W hw, hc W hw⟩
      have hle : Z ≤ Y := h
      obtain ⟨y, hy, heq⟩ := (V.group_isGreatest Y).1
      have hY : V.data.g Y ≤ V.data.g Z := heq.symm.le.trans (hg y (he.symm ▸ ⟨W, hw, hy⟩))
      have he' : Z = Y := by
        by_contra hn
        exact hs Y (lt_of_le_of_ne hle hn) (le_antisymm hY (V.group_mono hle))
      rw [he']
      exact hxW
    · exact Or.inr ⟨W, ⟨hw, h⟩, hxW⟩

end ZilberPink.Coordinates
