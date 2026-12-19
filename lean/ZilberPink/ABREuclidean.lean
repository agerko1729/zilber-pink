import ZilberPink.ABRProjection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean coordinates for the quotient gauge
-/

namespace ZilberPink.Coordinates.Tensor

open Module
open scoped ComplexOrder
noncomputable section

variable {F : Type} [AddCommGroup F] [Module ℂ F]

private theorem euclidean_injection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (t : F →ₗ[ℂ] E) (hi : Function.Injective t) :
    ∃ e : F ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ F)), ∀ x, ‖e x‖ = ‖t x‖ := by
  let b := LinearEquiv.ofInjective t hi
  let o := (stdOrthonormalBasis ℂ t.range).reindex (finCongr b.finrank_eq.symm)
  exact ⟨b.trans o.repr.toLinearEquiv,fun x => o.repr.norm_map (b x)⟩

theorem exists_gram_coordinates {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosDef) (t : F →ₗ[ℂ] (ι → ℂ)) (ht : Function.Injective t) :
    ∃ e : F ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ F)), ∀ x, ‖e x‖ = gramLength A (t x) := by
  letI := A.toNormedAddCommGroup hA
  letI := A.toInnerProductSpace hA.posSemidef
  obtain ⟨e,h⟩ := euclidean_injection t ht
  refine ⟨e,fun x => ?_⟩
  have he := h x
  change ‖e x‖ = Real.sqrt (dotProduct (A.mulVec (t x)) (star (t x))).re at he
  rw [dotProduct_comm _ (star (t x))] at he
  exact he

end
end ZilberPink.Coordinates.Tensor
