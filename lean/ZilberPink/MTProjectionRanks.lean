import ZilberPink.Realization

/-!
# Passing filtered projections to coordinates

This transfers the four ranks from the spaces of matrices in
a common marking to the vector-space interface of §8.
-/

namespace ZilberPink.Filtered

open Module

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]

private theorem rank_map_eq (e : E ≃ₗ[ℂ] D) (F A : Submodule ℂ E) :
    rank (F.map e.toLinearMap) (A.map e.toLinearMap) = rank F A := by
  rw [rank, ← Submodule.map_inf _ e.injective, e.finrank_map_eq, e.finrank_map_eq, rank]

theorem ProjectionRanks.of_map [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] (f : E →ₗ[ℂ] D)
    {F U W : Submodule ℂ E} {G : Submodule ℂ D} (hle : U ≤ W) (hu : Strict f F G U) (hw : Strict f F G W) :
    ProjectionRanks (rank F U) (rank F W) (rank G (U.map f)) (rank G (W.map f)) := by
  let e := (finBasis ℂ E).equivFun
  let d := (finBasis ℂ D).equivFun
  let g := d.toLinearMap.comp (f.comp e.symm.toLinearMap)
  have hm (A : Submodule ℂ E) : (A.map e.toLinearMap).map g = (A.map f).map d.toLinearMap := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext v
    simp [g]
  have hs (A : Submodule ℂ E) (ha : Strict f F G A) :
      Strict g (F.map e.toLinearMap) (G.map d.toLinearMap) (A.map e.toLinearMap) := by
    rw [Strict, ← Submodule.map_inf _ e.injective, hm, hm, ← Submodule.map_inf _ d.injective, ha]
  refine ⟨_, _, g, _, _, _, _, Submodule.map_mono hle, hs U hu, hs W hw,
    rank_map_eq e F U, rank_map_eq e F W, ?_, ?_⟩ <;> rw [hm, rank_map_eq]

end ZilberPink.Filtered
