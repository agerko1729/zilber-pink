import ZilberPink.BKUAnchorIncrementRank
import ZilberPink.EARank

/-!
# Two filtered projections with jointly trivial kernel modulo the filtration
-/

namespace ZilberPink.Coordinates.JointCentralizer

open Function Set Filter
open scoped Topology
noncomputable section

variable {E D T : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    {F A : Submodule ℂ E} {G : Submodule ℂ D} {H : Submodule ℂ T}
    {f : E →ₗ[ℂ] D} {g : E →ₗ[ℂ] T}

theorem rank_bounds (h : ∀ x ∈ A, x ∈ F ↔ f x ∈ G ∧ g x ∈ H) :
    Filtered.rank G (A.map f) ≤ Filtered.rank F A ∧
      Filtered.rank F A ≤ Filtered.rank G (A.map f) + Filtered.rank H (A.map g) := by
  have hf : A ⊓ F ≤ G.comap f := fun _ hx => ((h _ hx.1).mp hx.2).1
  let L := A ⊓ G.comap f
  have he : Filtered.rank F A - Filtered.rank G (A.map f) = Filtered.rank F L :=
    Filtered.rank_sub_map_of_preserves hf
  have hg : Filtered.rank H (L.map g) = Filtered.rank F L := by
    apply Filtered.rank_map_of_iff
    intro x hx
    exact ⟨fun ht => (h x hx.1).mpr ⟨hx.2,ht⟩,fun ht => ((h x hx.1).mp ht).2⟩
  have hi : Filtered.rank H (L.map g) ≤ Filtered.rank H (A.map g) :=
    Filtered.rank_mono H (Submodule.map_mono inf_le_left)
  have hn := Filtered.rank_nonneg F L
  omega

end
end ZilberPink.Coordinates.JointCentralizer
