import ZilberPink.MDSubspace
import ZilberPink.HodgeMetric

/-!
# Invariant complements for complex subspaces

The orthogonal complement for a positive definite matrix is
preserved by every matrix whose adjoint preserves the subspace.
-/

namespace ZilberPink.Coordinates.ComplexEmbedding

open Set Matrix
open scoped ComplexOrder

variable {r s : ℕ} (E : ComplexEmbedding r s) {H A T : Mat r}

noncomputable def perpendicular (H : Mat r) : Submodule ℂ (Vec r) :=
  (E.A.conjTranspose * H).mulVecLin.ker

theorem isCompl_perpendicular (hH : H.PosDef) : IsCompl E.space (E.perpendicular H) := by
  let L := E.A.conjTranspose * H
  let K := L * E.A
  have hk : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (hH.conjTranspose_mul_mul_same E.leftInverse.injective).isUnit
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro x ⟨y, rfl⟩ hy
    change L.mulVec (E.A.mulVec y) = 0 at hy
    rw [mulVec_mulVec] at hy
    have he : y = 0 := by
      rw [← one_mulVec y, ← K.nonsing_inv_mul hk, ← mulVec_mulVec, show K.mulVec y = 0 from hy, mulVec_zero]
    rw [he, map_zero]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    let y := E.A.mulVec (K⁻¹.mulVec (L.mulVec x))
    refine Submodule.mem_sup.mpr ⟨y, E.mem_space _, x - y, ?_, by abel⟩
    change L.mulVec (x - y) = 0
    rw [mulVec_sub, show y = E.A.mulVec (K⁻¹.mulVec (L.mulVec x)) from rfl, mulVec_mulVec]
    change L.mulVec x - K.mulVec (K⁻¹.mulVec (L.mulVec x)) = 0
    rw [mulVec_mulVec, K.mul_nonsing_inv hk, one_mulVec, sub_self]

theorem mapsTo_perpendicular (h : A.conjTranspose * H = H * T) (hH : H.IsHermitian)
    (hT : MapsTo T.mulVec E.space E.space) :
    MapsTo A.mulVec (E.perpendicular H) (E.perpendicular H) := by
  have he : H * A = T.conjTranspose * H := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hH.eq] using congrArg conjTranspose h
  let L := E.A.conjTranspose * H
  have hh : L * A = (E.l T).conjTranspose * L := by
    unfold L
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, ← conjTranspose_mul,
      E.preserves_iff.mpr hT, conjTranspose_mul, Matrix.mul_assoc]
  intro v hv
  change L.mulVec v = 0 at hv
  change L.mulVec (A.mulVec v) = 0
  rw [mulVec_mulVec, hh, ← mulVec_mulVec, hv, mulVec_zero]

end ZilberPink.Coordinates.ComplexEmbedding
