import ZilberPink.ScottLogLie
import ZilberPink.AdjointTraceAction
import ZilberPink.GroupRigidityTrace

/-! Arithmetic differentiation commutes with the adjoint action on the moving lattice. -/

namespace ZilberPink.ScottLog

open Set Function Matrix Coordinates
noncomputable section

variable {r s : ℕ} (E : IntegralEmbedding (r*r) s) (δ : ArithmeticDerivation)

private theorem vec_mulVec (T : Mat s) (x : Vec s) :
    δ ∘ T.mulVec x = (δ.mat T).mulVec x + T.mulVec (δ ∘ x) := by
  ext i
  simp only [Function.comp_apply,mulVec,dotProduct,Pi.add_apply,ArithmeticDerivation.mat,map_sum,δ.leibniz,
    smul_eq_mul,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mat_asMatrix (x : Vec s) :
    δ.mat (E.asMatrix ℂ x) = E.asMatrix ℂ (δ ∘ x) := by
  ext i j
  change δ (∑ k, (E.entry (Segre.index i j) k : ℂ) * x k) =
    ∑ k, (E.entry (Segre.index i j) k : ℂ) * δ (x k)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [δ.leibniz]

theorem log_acts {T : Mat r} {U : Mat s} (h : E.Acts T U) (ht : T.det ≠ 0) (hu : U.det ≠ 0) (x : Vec s) :
    δ.logMatrix T * E.asMatrix ℂ x - E.asMatrix ℂ x * δ.logMatrix T =
      E.asMatrix ℂ ((δ.logMatrix U).mulVec x) := by
  have hi := isUnit_iff_ne_zero.mpr ht
  have he (v : Vec s) : E.asMatrix ℂ (U.mulVec v) * T = T * E.asMatrix ℂ v := (h v).symm
  let v := U⁻¹.mulVec x
  have hv : U.mulVec v = x := by
    rw [show v = U⁻¹.mulVec x from rfl,mulVec_mulVec,U.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hu),one_mulVec]
  have hh := congrArg δ.mat (he v)
  rw [δ.mat_mul,δ.mat_mul,mat_asMatrix,mat_asMatrix,vec_mulVec,map_add,add_mul,he,hv] at hh
  have h' : E.asMatrix ℂ ((δ.mat U).mulVec v) * T + E.asMatrix ℂ x * δ.mat T =
      δ.mat T * E.asMatrix ℂ v := by
    rw [add_right_comm] at hh
    exact add_right_cancel hh
  have ha : E.asMatrix ℂ v * T⁻¹ = T⁻¹ * E.asMatrix ℂ x := by
    apply ((Matrix.isUnit_iff_isUnit_det T).mpr hi).mul_left_cancel
    rw [←mul_assoc,h v,hv,mul_assoc,T.mul_nonsing_inv hi,mul_one,←mul_assoc,T.mul_nonsing_inv hi,one_mul]
  have hb := congrArg (· * T⁻¹) h'
  simp only [add_mul,mul_assoc,T.mul_nonsing_inv hi,mul_one,ha] at hb
  rw [←mul_assoc (δ.mat T)] at hb
  have hc : (δ.mat U).mulVec v = (δ.logMatrix U).mulVec x := mulVec_mulVec _ _ _
  rw [hc] at hb
  exact sub_eq_iff_eq_add.mpr hb.symm

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)

theorem log_acts_value {T : Mat r} {U : Mat D.s} (h : D.E.Acts T U)
    (ht : T ∈ V.algebraicMonodromy z) (hu : U.det ≠ 0) {v : Vec D.s}
    (hv : D.E.adjointMap ℂ v = δ.logMatrix U) : δ.logMatrix T = D.E.asMatrix ℂ v := by
  have hk : δ.logMatrix T ∈ D.movingLie ℂ := by
    rw [D.movingLie_complex]
    exact δ.logMatrix_mem (V.rational_algebraicMonodromy z) ht
  obtain ⟨w,hw⟩ := (D.movingLieEquiv ℂ).surjective ⟨_,hk⟩
  have he : D.E.asMatrix ℂ w = δ.logMatrix T := congrArg Subtype.val hw
  suffices w = v by rw [←he,this]
  apply D.adjointMap_injective ℂ
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  apply (D.E.left_asMatrix ℂ).injective
  rw [D.E.adjoint_mulVec,D.moving_br_matrix,he,hv]
  exact log_acts D.E δ h ((V.rational_algebraicMonodromy z).det_ne ht) hu y

end
end ZilberPink.ScottLog
