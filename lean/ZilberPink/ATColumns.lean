import ZilberPink.ATTest
import ZilberPink.AVEmbedding
import ZilberPink.ENFiltration

/-!
# The saturated moving lattice over a coefficient field

Both the embedding and the left inverse have integral
entries. The maps can thus be evaluated over any field.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Arithmetic EndHodge

variable {r t : ℕ} (E : IntegralEmbedding (r * r) t) (K : Type*) [Field K]

noncomputable def asMatrix : (Fin t → K) →ₗ[K] Square K r where
  toFun v := unpack ((E.entry.map (Int.castRingHom K)).mulVec v)
  map_add' _ _ := by rw [Matrix.mulVec_add]; rfl
  map_smul' _ _ := by rw [Matrix.mulVec_smul]; rfl

noncomputable def asVector : Square K r →ₗ[K] (Fin t → K) :=
  (E.retract.map (Int.castRingHom K)).mulVecLin.comp (LinearMap.pi Arithmetic.entry)

theorem left_asMatrix : Function.LeftInverse (E.asVector K) (E.asMatrix K) := by
  intro u
  change (E.retract.map (Int.castRingHom K)).mulVec (pack (unpack ((E.entry.map (Int.castRingHom K)).mulVec u))) = u
  rw [pack_unpack, Matrix.mulVec_mulVec, ← Matrix.map_mul, E.left_inv,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem mem_range_asMatrix (A : Square K r) :
    A ∈ (E.asMatrix K).range ↔ entries A ∈ (E.entry.map (Int.castRingHom K)).mulVecLin.range := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, (pack_unpack _).symm⟩
  rintro ⟨u, hu⟩
  exact ⟨u, (congrArg unpack hu).trans (unpack_pack A)⟩

theorem asMatrix_asVector {A : Square K r} (h : A ∈ (E.asMatrix K).range) :
    E.asMatrix K (E.asVector K A) = A := by
  obtain ⟨u, rfl⟩ := h
  rw [E.left_asMatrix]

noncomputable def br (x y : Fin t → K) : Fin t → K :=
  E.asVector K (E.asMatrix K x * E.asMatrix K y - E.asMatrix K y * E.asMatrix K x)

end ZilberPink.Coordinates.IntegralEmbedding
