import ZilberPink.GradingProjectorTrace
import ZilberPink.GradingProjectorCert

/-!
# Uniqueness of the rational orthogonal projector and its compatibility with the grading
-/

namespace ZilberPink.Coordinates.GradingProjector

open Function Set Filter
open scoped Topology
noncomputable section

open Module Matrix
variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

open EndHodge
variable {U : Submodule ℂ (Vec r)}

theorem Projector.mul_eq (P T : Projector Q U) : P.val*T.val = T.val := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  rw [←mulVec_mulVec,P.fixes _ (T.lands _)]

theorem Projector.unique (P T : Projector Q U) (h : Polarized 0 a Q B) : P.val = T.val := by
  let K := Q.map (algebraMap ℚ ℂ)
  have hp : K * P.val = P.val.transpose * K := P.adj
  have ht : K * T.val = T.val.transpose * K := T.adj
  have he : K * P.val = K * T.val := by
    calc
      _ = K * (T.val * P.val) := by rw [T.mul_eq]
      _ = (P.val * T.val).transpose * K := by rw [←mul_assoc,ht,mul_assoc,hp,←mul_assoc,transpose_mul]
      _ = _ := by rw [P.mul_eq,ht]
  have hf := congrArg (fun X => K⁻¹*X) he
  simpa only [←mul_assoc,nonsing_inv_mul K h.form_unit,one_mul] using hf

variable {w : ℤ} {R : Submodule ℂ (Mat r)}

theorem Projector.commute (h : Polarized w a Q B) (hr : RationalSpace R)
    (hc : GradingLie.Closed R) (ha : grade w a B ∈ R) (P : Projector (form Q) (subspace R)) :
    ∀ z ≠ 0, Commute P.val (torusOperator 0 (label a) (action B) z) := by
  obtain ⟨T,ht⟩ := exists_projector_lie h hr hc ha
  rwa [P.unique T (EndHodge.polarized h)]

theorem Projector.normalized (P : Projector (form Q) (subspace R)) (hr : RationalSpace R)
    (hB : B.det ≠ 0) (he : ∀ z ≠ 0, Commute P.val (torusOperator 0 (label a) (action B) z)) :
    pointGroup w a B ⊆ normalizer R := by
  apply pointGroup_le _ _ _ (rational_normalizer hr)
  rw [hodgeTorus_eq_range w a B hB]
  rintro _ ⟨⟨z,hz⟩,rfl⟩
  let T := torusOperator w a B z
  have hdet := (rational_pointGroup w a B hB).det_ne (torus_le_pointGroup w a B (torusOperator_mem w a B hB hz))
  refine ⟨hdet,fun X hx => ?_⟩
  have h := he z hz
  rw [←action_torusOperator w a hB hz] at h
  have hf : pack X ∈ subspace R := by rwa [mem_subspace,unpack_pack]
  have hk := P.lands ((action T).mulVec (pack X))
  rw [mulVec_mulVec,h.eq,←mulVec_mulVec,P.fixes _ hf] at hk
  change unpack ((pair T T⁻¹).mulVec (pack X)) ∈ R at hk
  rwa [unpack_mulVec,unpack_pack] at hk

end
end ZilberPink.Coordinates.GradingProjector
