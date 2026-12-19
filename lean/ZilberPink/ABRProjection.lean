import ZilberPink.ABRBounds
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Minimal lifts for a positive quotient gauge

A linear splitting orthogonal to the kernel realizes
the quotient length on every vector simultaneously.
-/

namespace ZilberPink.Coordinates.Tensor

open scoped ComplexOrder InnerProductSpace
noncomputable section

variable {F : Type} [AddCommGroup F] [Module ℂ F]

private theorem minimal_projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    ∃ p : E →ₗ[ℂ] E, (∀ v, v - p v ∈ K) ∧ (∀ v ∈ K, p v = 0) ∧ ∀ v, ‖p v‖ ≤ ‖v‖ := by
  refine ⟨Kᗮ.starProjection.toLinearMap,fun v => ?_,fun v hv => ?_,fun v => ?_⟩
  · change v - Kᗮ.starProjection v ∈ K
    rw [Submodule.starProjection_orthogonal_val,sub_sub_cancel]
    exact K.starProjection_apply_mem v
  · change Kᗮ.starProjection v = 0
    rw [Submodule.starProjection_orthogonal_val,(Submodule.starProjection_eq_self_iff (K := K)).mpr hv,sub_self]
  change ‖Kᗮ.starProjection v‖ ≤ ‖v‖
  exact Submodule.norm_starProjection_apply_le _ _

private theorem exists_minimal_split {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (f : E →ₗ[ℂ] F) (hf : Function.Surjective f) :
    ∃ t : F →ₗ[ℂ] E, (∀ x, f (t x) = x) ∧ ∀ v, ‖t (f v)‖ ≤ ‖v‖ := by
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have he (x) : f (s x) = x := LinearMap.congr_fun hs x
  haveI : CompleteSpace f.ker := FiniteDimensional.complete ℂ _
  obtain ⟨p,hp,hk,hn⟩ := minimal_projection f.ker
  refine ⟨p.comp s,fun x => ?_,fun v => ?_⟩
  · have h := LinearMap.mem_ker.mp (hp (s x))
    rw [map_sub,he,sub_eq_zero] at h
    exact h.symm
  have h : s (f v) - v ∈ f.ker := by
    rw [LinearMap.mem_ker,map_sub,he,sub_self]
  have hv := hk _ h
  rw [map_sub,sub_eq_zero] at hv
  change ‖p (s (f v))‖ ≤ _
  rw [hv]
  exact hn v

theorem exists_gram_split {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.PosDef) (f : (ι → ℂ) →ₗ[ℂ] F) (hf : Function.Surjective f) :
    ∃ t : F →ₗ[ℂ] (ι → ℂ), (∀ x, f (t x) = x) ∧
      ∀ v, gramLength A (t (f v)) ≤ gramLength A v := by
  letI := A.toNormedAddCommGroup hA
  letI := A.toInnerProductSpace hA.posSemidef
  obtain ⟨t,ht,h⟩ := exists_minimal_split f hf
  refine ⟨t,ht,fun v => ?_⟩
  have he := h v
  change Real.sqrt (dotProduct (A.mulVec (t (f v))) (star (t (f v)))).re ≤
    Real.sqrt (dotProduct (A.mulVec v) (star v)).re at he
  rw [dotProduct_comm _ (star (t (f v))),dotProduct_comm _ (star v)] at he
  exact he

end
end ZilberPink.Coordinates.Tensor
