import ZilberPink.AKSpan
import ZilberPink.AVEmbedding

/-!
# Integral columns describing the tangent space

An integral embedding describing the complex tangent also
describes the tangent over every characteristic-zero field.
The fields need not be embedded in a common field.
-/

namespace ZilberPink.Arithmetic

open Coordinates

variable {r t : ℕ}

private noncomputable def columns (K : Type*) [Field K] (E : IntegralEmbedding (r*r) t) :
    Submodule K (Square K r) :=
  (E.entry.map (Int.castRingHom K)).mulVecLin.range.comap (LinearMap.pi entry)

variable {K L : Type*} [Field K] [Field L] (E : IntegralEmbedding (r*r) t)

private theorem columns_of_add (f : K →+ L) {A : Square K r} (h : A ∈ columns K E) :
    A.map f ∈ columns L E := by
  obtain ⟨u, hu⟩ := h
  refine ⟨f ∘ u, funext fun i => ?_⟩
  have hi := congrArg f (congrFun hu i)
  change f (∑ j, (E.entry i j : K) * u j) = f (entries A i) at hi
  change ∑ j, (E.entry i j : L) * f (u j) = f (entries A i)
  simpa only [map_sum, ← zsmul_eq_mul, map_zsmul] using hi

variable [CharZero K]

private theorem columns_map_iff (A : Square ℚ r) :
    A.map (algebraMap ℚ K) ∈ columns K E ↔ A ∈ columns ℚ E := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap ℚ K).injective)
    have he : (A.map (algebraMap ℚ K)).map f.toAddMonoidHom = A := by
      ext i j
      exact LinearMap.congr_fun hf (A i j)
    rw [← he]
    exact columns_of_add E f.toAddMonoidHom h
  · exact columns_of_add E (algebraMap ℚ K).toAddMonoidHom

theorem tangent_iff_columns {S : Set (Square ℚ r)}
    (hE : ∀ A : Square ℂ r, Tangent ℂ (castSet ℂ S) A ↔ entries A ∈ E.space) (A : Square K r) :
    Tangent K (castSet K S) A ↔ entries A ∈ (E.entry.map (Int.castRingHom K)).mulVecLin.range := by
  have hr (B : Square ℚ r) : Tangent ℚ S B ↔ B ∈ columns ℚ E :=
    ((tangent_map_iff (K := ℂ) B).symm.trans (hE _)).trans (columns_map_iff (K := ℂ) E B)
  change Tangent K (castSet K S) A ↔ A ∈ columns K E
  constructor
  · intro h
    exact matrix_mem_of_functionals fun f => (columns_map_iff E _).mpr ((hr _).mp (h.map_functional f))
  · intro h
    change A ∈ matrixTangent (castSet K S)
    exact matrix_mem_of_functionals fun f =>
      (tangent_map_iff _).mpr ((hr _).mpr (columns_of_add E f.toAddMonoidHom h))

end ZilberPink.Arithmetic
