import ZilberPink.ATColumns
import ZilberPink.MMBracket

/-!
# Integral structure constants of the moving bracket

The same matrix embeds the moving system into its
endomorphisms in every coefficient field.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Arithmetic EndHodge

variable {r s : ℕ} (E : IntegralEmbedding (r * r) s)

def structureMatrix : Matrix (Fin (s * s)) (Fin s) ℤ :=
  fun i j => pack (E.retract * (pair (unpack (E.entry.col j)) 1 - pair 1 (unpack (E.entry.col j))) * E.entry) i

variable (K : Type*) [Field K]

noncomputable def adjointMap : (Fin s → K) →ₗ[K] Square K s where
  toFun v := unpack ((E.structureMatrix.map (Int.castRingHom K)).mulVec v)
  map_add' _ _ := by rw [Matrix.mulVec_add]; rfl
  map_smul' _ _ := by rw [Matrix.mulVec_smul]; rfl

theorem adjoint_single (j : Fin s) :
    E.adjointMap K (Pi.single j 1) = (E.retract.map (Int.castRingHom K)) *
      (pair (E.asMatrix K (Pi.single j 1)) 1 - pair 1 (E.asMatrix K (Pi.single j 1))) *
      (E.entry.map (Int.castRingHom K)) := by
  let f := Int.castRingHom K
  let X := unpack (E.entry.col j)
  have hx : E.asMatrix K (Pi.single j 1) = X.map f := by
    change unpack ((E.entry.map f).mulVec (Pi.single j 1)) = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hx]
  change unpack ((E.structureMatrix.map f).mulVec (Pi.single j 1)) = _
  rw [Matrix.mulVec_single_one]
  change unpack (pack ((E.retract * (pair X 1 - pair 1 X) * E.entry).map f)) = _
  rw [unpack_pack, Matrix.map_mul, Matrix.map_mul, Matrix.map_sub _ f.map_sub, pair_map, pair_map,
    Matrix.map_one _ f.map_zero f.map_one]

theorem structureMatrix_complex : E.structureMatrix.map (Int.castRingHom ℂ) = E.bracketMatrix := by
  ext i j
  have h := E.adjoint_single ℂ j
  have he : E.adjointMap ℂ (Pi.single j 1) = E.ad (E.basisMap (Pi.single j 1)) := by
    rw [h, E.ad_apply]
    rfl
  have hh := congrArg pack he
  rw [← E.bracketMatrix_mulVec] at hh
  change pack (unpack ((E.structureMatrix.map (Int.castRingHom ℂ)).mulVec (Pi.single j 1))) = _ at hh
  rw [pack_unpack, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hh
  exact congrFun hh i

end ZilberPink.Coordinates.IntegralEmbedding
