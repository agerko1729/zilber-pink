import ZilberPink.AKColumns
import ZilberPink.AVAdjoint
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Common integral columns over all coefficient fields

Rational linear maps preserve tangency entrywise.
A saturated lattice in the complex tangent then gives
one presentation independent of the coefficient field.
-/

namespace ZilberPink.Arithmetic

open Coordinates

variable {r : ℕ} {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

theorem Tangent.map_linear {S : Set (Square ℚ r)} {A : Square K r}
    (h : Tangent K (castSet K S) A) (f : K →ₗ[ℚ] L) :
    Tangent L (castSet L S) (A.map f) := by
  change A.map f ∈ matrixTangent (castSet L S)
  exact matrix_mem_of_functionals fun g => (tangent_map_iff _).mpr (h.map_functional (g.comp f))

theorem exists_tangent_columns (S : Set (Square ℚ r)) :
    ∃ (t : ℕ) (E : IntegralEmbedding (r*r) t),
      (∀ A : Square ℂ r, Tangent ℂ (castSet ℂ S) A ↔ entries A ∈ E.space) ∧
      ∀ (K : Type*) [Field K] [CharZero K] (A : Square K r),
        Tangent K (castSet K S) A ↔ entries A ∈ (E.entry.map (Int.castRingHom K)).mulVecLin.range := by
  let U := EndHodge.subspace (matrixTangent (castSet ℂ S))
  have hu : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U := by
    intro σ v hv
    change Tangent ℂ (castSet ℂ S) (EndHodge.unpack v) at hv
    exact hv.map_linear σ.toRingHom.toRatAlgHom.toLinearMap
  obtain ⟨t, a, l, hl, he⟩ := exists_integral_embedding U hu
  let E : IntegralEmbedding (r*r) t := ⟨a, l, hl⟩
  change E.space = U at he
  have h (A : Square ℂ r) : Tangent ℂ (castSet ℂ S) A ↔ entries A ∈ E.space := by
    rw [he]
    change _ ↔ Tangent ℂ (castSet ℂ S) (EndHodge.unpack (EndHodge.pack A))
    rw [EndHodge.unpack_pack]
  exact ⟨t, E, h, fun _ _ _ A => tangent_iff_columns E h A⟩

end ZilberPink.Arithmetic
