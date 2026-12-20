import ZilberPink.BKUFieldRank
import ZilberPink.DriftLieProjection
import ZilberPink.MONormalizer

/-!
# Equivariance of the Hodge projector under the Lie normalizer

Although defined with the polarization, the projector is also
orthogonal for the trace pairing. All invertible normalizers
preserve this pairing, with no reality or isometry assumption.
-/

namespace ZilberPink.Coordinates

open Matrix EndHodge
noncomputable section

variable {r : ℕ}

namespace GradingProjector

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
    (h : Polarized w a Q B)
    (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B h.basis))))

private theorem trace_conjugate (Z X Y : Mat r) :
    ((Z*X*Z⁻¹)*Y).trace = (X*(Z⁻¹*Y*Z)).trace := by
  rw [mul_assoc Z X, mul_assoc Z, trace_mul_comm Z]
  simp only [mul_assoc]

theorem projectLie_conjugate {Z : Mat r} (hz : Z ∈ normalizer (lieSpace (rational_pointGroup w a B h.basis)))
    (X : Mat r) : projectLie h P (Z*X*Z⁻¹) = Z*projectLie h P X*Z⁻¹ := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun Y => ?_
  have hy := (inv_mem_normalizer hz).2 _ (projectLie_mem h P Y)
  rw [Z.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hz.1)] at hy
  have hx := hz.2 _ (projectLie_mem h P X)
  rw [projectLie_selfAdjoint, trace_conjugate, ← projectLie_trace h P X hy,
    ← trace_conjugate, ← projectLie_selfAdjoint, projectLie_fixes h P hx]

private theorem action_pack (Z X : Mat r) : (action Z).mulVec (pack X) = pack (Z*X*Z⁻¹) := by
  apply (unpackEquiv r).injective
  change unpack ((action Z).mulVec (pack X)) = unpack (pack (Z*X*Z⁻¹))
  rw [action, unpack_mulVec, unpack_pack, unpack_pack]

theorem commute_normalizer {Z : Mat r} (hz : Z ∈ normalizer (lieSpace (rational_pointGroup w a B h.basis))) :
    Commute (action Z) P.val := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  let X := unpack v
  have he (Y : Mat r) : P.val.mulVec (pack Y) = pack (projectLie h P Y) := (pack_unpack _).symm
  rw [show v = pack X from (pack_unpack _).symm, ←mulVec_mulVec, ←mulVec_mulVec,
    action_pack, he, he, action_pack, projectLie_conjugate h P hz X]

end GradingProjector

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (x : X) {Z A T : Mat r}

theorem gradingVector_fixed (hz : Z ∈ normalizer (V.pointLieSpace x)) :
    (action (action Z)).mulVec (V.gradingVector x) = V.gradingVector x := by
  have he := GradingProjector.commute_normalizer (V.polarized x x (V.covers x)) (V.gradingProjector x) hz
  rw [gradingVector, GradingProjector.action_pack, he.eq, mul_assoc (V.gradingProjector x).val,
    (action Z).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (action_det_ne hz.1)), mul_one]

/-- A comparison and a conjugate of the central comparison give identical
projectors whenever their ratio normalizes the point Lie algebra. -/
theorem gradingVector_conjugate (σ : ArithmeticAut) (hA : A.det ≠ 0)
    (hz : (σ.toRingHom.mapMatrix A)⁻¹ * T ∈ normalizer (V.pointLieSpace x)) :
    (action (action T)).mulVec (V.gradingVector x) =
      σ ∘ (action (action A)).mulVec (V.gradingVector x) := by
  let E := A.map σ.toRingHom
  have he : E.det ≠ 0 := by
    change (σ.toRingHom.mapMatrix A).det ≠ 0
    rwa [← RingHom.map_det, map_ne_zero]
  have hh := V.gradingVector_fixed x hz
  change (action (action (E⁻¹*T))).mulVec (V.gradingVector x) = _ at hh
  rw [show T = E * (E⁻¹*T) by
    rw [← mul_assoc, E.mul_nonsing_inv (isUnit_iff_ne_zero.mpr he), one_mul],
    action_mul, action_mul, ←mulVec_mulVec, hh]
  rw [show E = A.map σ.toRingHom from rfl, action_map_hom _ hA, action_map_hom _ (action_det_ne hA)]
  ext i
  have hr (j) : σ (V.gradingVector x j) = V.gradingVector x j := by
    obtain ⟨q, hq⟩ := V.gradingVector_rational x j
    rw [← hq, map_ratCast]
  simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, hr]
  rfl

end Variation
end
end ZilberPink.Coordinates
