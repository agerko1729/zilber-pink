import ZilberPink.ComponentAction
import ZilberPink.CountStrata

/-!
# Irreducible components from count strata

If membership in a classically closed set is locally constant at fixed
count, each component is already a component of an upper level set.
Its level is the minimum count on that component.
-/

namespace ZilberPink

open Filter Set TopologicalSpace
open scoped Topology

/-- A class containing all components of a closed set recovers the set
by a finite union of its maximal members inside that set. -/
theorem finiteLocus_inter_inside {X : Type} [TopologicalSpace X] [NoetherianSpace X]
    {S : Set (Subvariety X)} {A : Set X} (hA : IsClosed A)
    (hS : maximalMembers (inside A) ⊆ S) :
    FiniteLocus (S ∩ inside A) ∧ locus (S ∩ inside A) = A := by
  have hm : maximalMembers (S ∩ inside A) = maximalMembers (inside A) := by
    ext Z
    constructor
    · rintro ⟨⟨_, hz⟩, h⟩
      obtain ⟨Y, hy, hle⟩ := exists_maximal_inside hA hz
      have he : Z = Y := by
        by_contra hn
        exact h Y ⟨hS hy, hy.1⟩ (lt_of_le_of_ne hle hn)
      rw [he]
      exact hy
    · intro h
      exact ⟨⟨hS h, h.1⟩, fun Y hy => h.2 Y hy.2⟩
  have hu : A ⊆ locus (maximalMembers (inside A)) := by
    intro x hx
    let Z : Subvariety X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hz : Z ∈ inside A := closure_minimal (singleton_subset_iff.mpr hx) hA
    obtain ⟨Y, hy, hle⟩ := exists_maximal_inside hA hz
    exact mem_iUnion₂.mpr ⟨Y, hy, hle (subset_closure (mem_singleton x))⟩
  have hl : locus (S ∩ inside A) ⊆ A := by
    intro x hx
    obtain ⟨Z, hz, hxz⟩ := mem_iUnion₂.mp hx
    exact hz.2 hxz
  have hs : locus (maximalMembers (inside A)) ⊆ locus (S ∩ inside A) := by
    intro x hx
    obtain ⟨Z, hz, hxz⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨Z, ⟨hS hz, hz.1⟩, hxz⟩
  have he := Subset.antisymm hl (hu.trans hs)
  refine ⟨?_, he⟩
  rw [FiniteLocus, hm, he]
  exact ⟨finite_maximalMembers_inside hA, Subset.antisymm hu (hs.trans hl), hA⟩

namespace Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
  {A : Set X} {c : X → ℕ}

/-- For an algebraic locus it suffices that the count is upper semicontinuous
in the classical topology. Near a point of minimum count on the component,
an enlargement in the same upper level lies in the locus. -/
theorem maximalMembers_of_isClosed_count_strata (ha : IsClosed A)
    (hc : ∀ x, M.Near x (fun y => c y ≤ c x))
    (hl : ∀ x, M.Near x (fun y => c y = c x → (y ∈ A ↔ x ∈ A)))
    {Z : Subvariety X} (hz : Z ∈ maximalMembers (inside A)) :
    Z ∈ maximalMembers (inside {y | sInf (c '' (Z : Set X)) ≤ c y}) := by
  let k := sInf (c '' (Z : Set X))
  obtain ⟨x, hx, he⟩ : ∃ x ∈ (Z : Set X), c x = k :=
    Nat.sInf_mem (Z.isIrreducible.nonempty.image c)
  refine ⟨fun y hy => Nat.sInf_le ⟨y, hy, rfl⟩, ?_⟩
  intro Y hY hlt
  apply hz.2 Y _ hlt
  change (Y : Set X) ⊆ A
  by_contra hn
  have hcl : M.point x ∈ closure (M.value ⁻¹' ((Y : Set X) \ A)) := by
    rw [M.closure_diff ha hn]
    exact hlt.le hx
  apply mem_closure_iff_frequently.mp hcl
  apply (M.eventually_point_iff x _).mpr
  refine ((hc x).and (hl x)).mono ?_
  rintro y ⟨hy, hy'⟩ ⟨hyY, hyA⟩
  have hlo : k ≤ c y := hY hyY
  exact hyA ((hy' (by omega)).mpr (hz.1 hx))

/-- Zariski closed upper levels ensure algebraicity of the locus by
classical connectedness on strata. -/
theorem maximalMembers_of_count_strata (hc : ∀ k : ℕ, IsClosed {x | k ≤ c x})
    (ha : IsClosed (M.value ⁻¹' A)) (hl : ∀ x, M.Near x (fun y => c y = c x → (y ∈ A ↔ x ∈ A)))
    {Z : Subvariety X} (hz : Z ∈ maximalMembers (inside A)) :
    Z ∈ maximalMembers (inside {y | sInf (c '' (Z : Set X)) ≤ c y}) := by
  refine M.maximalMembers_of_isClosed_count_strata (M.isClosed_of_count_strata hc ha hl) ?_ hl hz
  intro x
  have hx : x ∈ {y | c x + 1 ≤ c y}ᶜ := Nat.not_succ_le_self _
  exact (M.near_of_isOpen (hc _).isOpen_compl hx).mono (fun _ hy => le_of_not_gt hy)

/-- If the components of each upper level belong to a specified class,
the class restricted to the locus has finitely many maximal members
whose union is exactly the locus. -/
theorem finiteLocus_of_count_strata {S : Set (Subvariety X)}
    (hc : ∀ k : ℕ, IsClosed {x | k ≤ c x})
    (hS : ∀ k : ℕ, maximalMembers (inside {x | k ≤ c x}) ⊆ S)
    (ha : IsClosed (M.value ⁻¹' A)) (hl : ∀ x, M.Near x (fun y => c y = c x → (y ∈ A ↔ x ∈ A))) :
    FiniteLocus (S ∩ inside A) ∧ locus (S ∩ inside A) = A := by
  letI := M.noetherian
  exact finiteLocus_inter_inside (M.isClosed_of_count_strata hc ha hl)
    (fun _ h => hS _ (M.maximalMembers_of_count_strata hc ha hl h))

end Coordinates.ProjectiveModel
end ZilberPink
