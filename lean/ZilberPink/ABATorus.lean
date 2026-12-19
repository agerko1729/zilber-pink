import ZilberPink.ZFAxis

/-!
# Testing full infinitesimal monodromy by torus containment

The containment is required in the marking of every point.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {hs : M.Smooth} {z : X} {V : Variation M r}

theorem FullMonodromyLie.torus_le_at (h : V.FullMonodromyLie hs z) (x : X) :
    hodgeTorus V.weight V.label (V.H x x) ⊆ V.algebraicMonodromy x :=
  (V.torus_subset_genericGroup x).trans (h.generic_le_at x)

theorem fullMonodromyLie_iff_torus (V : Variation M r) (hs : M.Smooth) (z : X) :
    V.FullMonodromyLie hs z ↔ ∀ x, hodgeTorus V.weight V.label (V.H x x) ⊆ V.algebraicMonodromy x := by
  refine ⟨fun h => h.torus_le_at, fun h => le_antisymm (V.lie_algebraicMonodromy_le hs z) ?_⟩
  apply lieSpace_mono (V.rational_genericGroup hs z) (V.rational_algebraicMonodromy z)
  rintro _ ⟨x, γ, T, ht, rfl⟩
  exact V.transport_maps_algebraicMonodromy γ
    (pointGroup_le _ _ _ (V.rational_algebraicMonodromy x) (h x) ht)

theorem FullMonodromyLie.at_point (h : V.FullMonodromyLie hs z) (x : X) : V.FullMonodromyLie hs x :=
  (V.fullMonodromyLie_iff_torus hs x).mpr h.torus_le_at

theorem fullMonodromyLie_rank_zero (V : Variation M 0) (hs : M.Smooth) (z : X) : V.FullMonodromyLie hs z := by
  apply (V.fullMonodromyLie_iff_torus hs z).mpr
  intro x A _
  have he : A = 1 := by ext i; exact Fin.elim0 i
  rw [he]
  exact (V.rational_algebraicMonodromy x).one_mem

end ZilberPink.Coordinates.Variation
