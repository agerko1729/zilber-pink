import ZilberPink.MIAction

/-!
# The internal bracket in coordinates

For a matrix subspace closed under brackets, the map from
its coordinates to the endomorphisms of those coordinates
is equivariant for every intertwining conjugation.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Set EndHodge

variable {r s : ℕ} (E : IntegralEmbedding (r * r) s)

noncomputable def basisMap : Vec s →ₗ[ℂ] Mat r := (unpackEquiv r).toLinearMap.comp E.A.mulVecLin

theorem basisMap_apply (v : Vec s) : E.basisMap v = unpack (E.A.mulVec v) := rfl

theorem basisMap_injective : Function.Injective E.basisMap := (unpackEquiv r).injective.comp E.injective

noncomputable def bracketMatrix : Matrix (Fin (s * s)) (Fin s) ℂ :=
  LinearMap.toMatrix' ((unpackEquiv s).symm.toLinearMap.comp (E.ad.comp E.basisMap))

theorem bracketMatrix_mulVec (v : Vec s) :
    E.bracketMatrix.mulVec v = pack (E.ad (E.basisMap v)) :=
  LinearMap.toMatrix'_mulVec _ v

theorem rational_bracketMatrix (σ : ℂ ≃+* ℂ) : E.bracketMatrix.map σ = E.bracketMatrix := by
  have hm (X : Mat r) : (E.ad X).map σ = E.ad (X.map σ) := by
    have he : (EndHodge.ad X).map σ = EndHodge.ad (X.map σ) := by
      rw [EndHodge.ad, Matrix.map_sub _ σ.map_sub]
      change (pair X 1).map σ.toRingHom - (pair 1 X).map σ.toRingHom = _
      rw [pair_map, pair_map, Matrix.map_one _ σ.toRingHom.map_zero σ.toRingHom.map_one]
      rfl
    have hl : E.L.map σ = E.L := E.coordinates.rational_q σ
    simp only [ad_apply, Matrix.map_mul, hl, he, E.rational_A]
  ext i j
  have he : E.bracketMatrix i j = pack (E.ad (unpack (E.A.col j))) i := by
    have h := E.bracketMatrix_mulVec (Pi.single j 1)
    rw [Matrix.mulVec_single_one, basisMap_apply, Matrix.mulVec_single_one] at h
    exact congrFun h i
  change σ (E.bracketMatrix i j) = E.bracketMatrix i j
  rw [he]
  have hh : (unpack (E.A.col j)).map σ = unpack (E.A.col j) :=
    Matrix.ext fun l k => congrFun (congrFun (E.rational_A σ) (Segre.index l k)) j
  change pack ((E.ad (unpack (E.A.col j))).map σ) i = _
  rw [hm, hh]

variable {E} {U : Submodule ℂ (Mat r)} (hE : E.space = subspace U)
include hE

theorem basisMap_mem (v : Vec s) : E.basisMap v ∈ U := mem_subspace.mp (hE.le (E.mem_space v))

theorem basisMap_range : E.basisMap.range = U := by
  refine le_antisymm (by rintro _ ⟨v, rfl⟩; exact basisMap_mem hE v) ?_
  intro T ht
  have hp : pack T ∈ E.space := by rw [hE, mem_subspace, unpack_pack]; exact ht
  exact ⟨E.L.mulVec (pack T), by rw [basisMap_apply, E.project hp, unpack_pack]⟩

theorem bracketMatrix_range : E.bracketMatrix.mulVecLin.range = subspace (U.map E.ad) := by
  have he : E.bracketMatrix.mulVecLin = (unpackEquiv s).symm.toLinearMap.comp (E.ad.comp E.basisMap) :=
    LinearMap.ext E.bracketMatrix_mulVec
  rw [he, LinearMap.range_comp, LinearMap.range_comp, basisMap_range hE, subspace, Submodule.comap_equiv_eq_map_symm]

theorem bracketMatrix_intertwine (hbr : ∀ X ∈ U, ∀ Y ∈ U, X * Y - Y * X ∈ U)
    {A : Mat r} {B : Mat s} (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hi : E.A * B = action A * E.A) :
    E.bracketMatrix * B = action B * E.bracketMatrix := by
  have he (v : Vec s) : E.basisMap (B.mulVec v) = A * E.basisMap v * A⁻¹ := by
    simp only [basisMap_apply, Matrix.mulVec_mulVec, hi]
    rw [← Matrix.mulVec_mulVec, action, unpack_mulVec]
  have hd (v u : Vec s) : E.basisMap ((E.ad (E.basisMap v)).mulVec u) =
      E.basisMap v * E.basisMap u - E.basisMap u * E.basisMap v :=
    ad_mulVec hE (hbr _ (basisMap_mem hE v)) u
  have hm (X Y : Mat r) : (A * X * A⁻¹) * (A * Y * A⁻¹) = A * (X * Y) * A⁻¹ := by
    simp only [mul_assoc]
    rw [← mul_assoc A⁻¹ A, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ha), one_mul]
  have hf (v : Vec s) : E.ad (E.basisMap (B.mulVec v)) * B = B * E.ad (E.basisMap v) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro u
    apply E.basisMap_injective
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hd, he, he, he, hd, hm, hm, mul_sub, sub_mul]
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, E.bracketMatrix_mulVec, E.bracketMatrix_mulVec]
  apply (unpackEquiv s).injective
  change unpack (pack (E.ad (E.basisMap (B.mulVec v)))) =
    unpack ((pair B B⁻¹).mulVec (pack (E.ad (E.basisMap v))))
  rw [unpack_pack, unpack_mulVec, unpack_pack, ← hf, mul_assoc, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hb), mul_one]

end ZilberPink.Coordinates.IntegralEmbedding
