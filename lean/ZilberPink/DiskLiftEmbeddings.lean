import ZilberPink.DiskMomentsEffective
import Mathlib.RingTheory.Norm.Transitivity

/-!
# All embeddings over a fixed embedding of the base field
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FieldCover

variable {k L H : Type} [Field k] [Field L] [Algebra k L]

variable [Field H]

structure Above (L : Type) [Field L] [Algebra k L] (φ : k →+* H) where
  map : Fin (Module.finrank k L) → L →+* H
  extends_map : ∀ i a, map i (algebraMap k L a) = φ a
  injective : Function.Injective map
  covers : ∀ σ : L →+* H, (∀ a, σ (algebraMap k L a) = φ a) → ∃ i, map i = σ
  norm : ∀ x : L, ∏ i, map i x = φ (Algebra.norm k x)

variable [FiniteDimensional k L] [Algebra.IsSeparable k L] [IsAlgClosed H]

theorem exists_above (φ : k →+* H) : Nonempty (Above L φ) := by
  letI : Algebra k H := φ.toAlgebra
  let e : Fin (Module.finrank k L) ≃ (L →ₐ[k] H) := (Fintype.equivFinOfCardEq (AlgHom.card k L H)).symm
  refine ⟨⟨fun i => (e i).toRingHom,fun i a => (e i).commutes a,?_,?_,?_⟩⟩
  · intro i j h
    exact e.injective (AlgHom.ext fun x => DFunLike.congr_fun h x)
  · intro σ h
    let ψ : L →ₐ[k] H := { __ := σ, commutes' := h }
    obtain ⟨i,hi⟩ := e.surjective ψ
    exact ⟨i,congrArg AlgHom.toRingHom hi⟩
  intro x
  exact (e.prod_comp (fun ψ : L →ₐ[k] H => ψ x)).trans (Algebra.norm_eq_prod_embeddings k H x).symm

end FieldCover
end
end ZilberPink.Precision.DiskMoments
