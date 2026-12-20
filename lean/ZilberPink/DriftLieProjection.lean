import ZilberPink.GradingProjectorAction
import ZilberPink.PairGainWeil

/-!
# The point Lie projector is self-adjoint for the trace pairing

The Lie algebra of the point group is closed under taking the
polarization adjoint, including in nonzero weight.
-/

namespace ZilberPink.Coordinates.GradingProjector

open Matrix EndHodge Set Function
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
    (h : Polarized w a Q B)
    (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B h.basis))))

private theorem adjoint_in_lie {T : Mat r} (ht : T ∈ lieSpace (rational_pointGroup w a B h.basis)) :
    ∃ U ∈ lieSpace (rational_pointGroup w a B h.basis),
      Q.map (algebraMap ℚ ℂ) * U = T.transpose * Q.map (algebraMap ℚ ℂ) := by
  let G := rational_pointGroup w a B h.basis
  let N := Q.map (algebraMap ℚ ℂ)
  by_cases hw : w = 0
  · refine ⟨-T,(lieSpace G).neg_mem ht,?_⟩
    have he := lie_formIsometries (lieSpace_mono G (rational_formIsometries Q) (h.pointGroup_le_isometries hw) ht)
    change T.transpose * N = -(N*T) at he
    rw [mul_neg,he]
  obtain ⟨c,he⟩ := lie_pointGroup_similitude h ht
  refine ⟨c • 1 - T,(lieSpace G).sub_mem ((lieSpace G).smul_mem _ (one_mem_lie_of_weight_ne_zero hw a B h.basis)) ht,?_⟩
  rw [mul_sub,mul_smul_comm,mul_one,←he,add_sub_cancel_right]

def projectLie (X : Mat r) : Mat r := unpack (P.val.mulVec (pack X))

theorem projectLie_mem (X : Mat r) : projectLie h P X ∈ lieSpace (rational_pointGroup w a B h.basis) :=
  P.lands (pack X)

theorem projectLie_fixes {T : Mat r} (ht : T ∈ lieSpace (rational_pointGroup w a B h.basis)) :
    projectLie h P T = T := by
  have he : pack T ∈ subspace (lieSpace (rational_pointGroup w a B h.basis)) := by rwa [mem_subspace,unpack_pack]
  rw [projectLie,P.fixes _ he,unpack_pack]

theorem projectLie_trace (X : Mat r) {T : Mat r} (ht : T ∈ lieSpace (rational_pointGroup w a B h.basis)) :
    (projectLie h P X * T).trace = (X*T).trace := by
  obtain ⟨U,hu,he⟩ := adjoint_in_lie h ht
  let K := (form Q).map (algebraMap ℚ ℂ)
  have hh : K.mulVec (pack U) = pack T.transpose := by
    rw [show K = action (Q.map (algebraMap ℚ ℂ)) from form_map h.nondegenerate]
    apply (unpackEquiv r).injective
    change unpack ((pair _ _).mulVec (pack U)) = unpack (pack T.transpose)
    rw [unpack_mulVec,unpack_pack,unpack_pack,he,mul_assoc,mul_nonsing_inv _ h.form_unit,mul_one]
  have hp : K*P.val = P.val.transpose*K := P.adj
  have hu' : P.val.mulVec (pack U) = pack U := P.fixes _ (by rwa [mem_subspace,unpack_pack])
  rw [←pack_trace,←pack_trace,projectLie,pack_unpack,←hh,←vecMul_transpose,←dotProduct_mulVec,
    mulVec_mulVec,←hp,←mulVec_mulVec,hu']

theorem projectLie_selfAdjoint (X Y : Mat r) :
    (projectLie h P X * Y).trace = (X * projectLie h P Y).trace := by
  rw [trace_mul_comm,←projectLie_trace h P Y (projectLie_mem h P X),trace_mul_comm,
    projectLie_trace h P X (projectLie_mem h P Y)]

end
end ZilberPink.Coordinates.GradingProjector
