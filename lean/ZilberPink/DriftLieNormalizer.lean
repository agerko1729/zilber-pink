import ZilberPink.DriftLieProjection
import ZilberPink.EARecover

/-!
# An infinitesimal normalizer commutes with the Lie projector

The trace pairing is invariant under conjugation by all invertible
matrices. The normalizing matrix need not preserve the polarization.
-/

namespace ZilberPink.Coordinates.GradingProjector

open Matrix EndHodge Set Function
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
    (h : Polarized w a Q B)
    (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B h.basis))))

private theorem trace_bracket (Z X Y : Mat r) :
    ((Z*X-X*Z)*Y).trace = -(X*(Z*Y-Y*Z)).trace := by
  rw [sub_mul,mul_sub,trace_sub,trace_sub,neg_sub,mul_assoc Z X Y,trace_mul_comm Z,mul_assoc X Y Z,mul_assoc]

theorem projectLie_bracket {Z : Mat r} (hz : Z ∈ lie (normalizer (lieSpace (rational_pointGroup w a B h.basis))))
    (X : Mat r) : projectLie h P (Z*X-X*Z) = Z*projectLie h P X-projectLie h P X*Z := by
  have hk (Y) := lie_normalizer_iff.mp hz _ (projectLie_mem h P Y)
  refine Matrix.ext_iff_trace_mul_right.mpr fun Y => ?_
  rw [projectLie_selfAdjoint,trace_bracket,←projectLie_trace h P X (hk Y),←trace_bracket,
    ←projectLie_selfAdjoint,projectLie_fixes h P (hk X)]

theorem commute_ad_of_normalizer {Z : Mat r} (hz : Z ∈ lie (normalizer (lieSpace (rational_pointGroup w a B h.basis)))) :
    Commute (ad Z) P.val := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  let X := unpack v
  have he (Y : Mat r) : P.val.mulVec (pack Y) = pack (projectLie h P Y) := (pack_unpack _).symm
  rw [show v = pack X from (pack_unpack _).symm,←mulVec_mulVec,←mulVec_mulVec,
    ad_mulVec_pack,he,he,ad_mulVec_pack,projectLie_bracket h P hz X]

end
end ZilberPink.Coordinates.GradingProjector
