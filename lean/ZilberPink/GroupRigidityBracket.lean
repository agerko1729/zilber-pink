import ZilberPink.YRMoving
import ZilberPink.HiggsScalarLogarithm

/-! The logarithmic field derivative of a bracket automorphism is a Lie derivation. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {s : ℕ} (E : IntegralEmbedding (r*r) s) (δ : ArithmeticDerivation)

theorem adjoint_conjugate {T : Mat s} (hT : T ∈ E.bracketGroup) (x : Vec s) :
    E.adjointMap ℂ (T.mulVec x) = T * E.adjointMap ℂ x * T⁻¹ := by
  have h : T * E.adjointMap ℂ x = E.adjointMap ℂ (T.mulVec x) * T := by
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    rw [←mulVec_mulVec,←mulVec_mulVec,E.adjoint_mulVec,E.adjoint_mulVec,hT.2]
  rw [h,mul_assoc,T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hT.1),mul_one]

private theorem vec_mulVec (T : Mat s) (x : Vec s) :
    δ ∘ T.mulVec x = (δ.mat T).mulVec x + T.mulVec (δ ∘ x) := by
  ext i
  simp only [Function.comp_apply,mulVec,dotProduct,Pi.add_apply,ArithmeticDerivation.mat,map_sum,δ.leibniz,
    smul_eq_mul,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mat_adjoint (x : Vec s) :
    δ.mat (E.adjointMap ℂ x) = E.adjointMap ℂ (δ ∘ x) := by
  ext i j
  change δ (∑ k, (E.structureMatrix (Segre.index i j) k : ℂ) * x k) =
    ∑ k, (E.structureMatrix (Segre.index i j) k : ℂ) * δ (x k)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [δ.leibniz]

theorem logMatrix_derives {T : Mat s} (hT : T ∈ E.bracketGroup) (x y : Vec s) :
    (δ.logMatrix T).mulVec (E.br ℂ x y) =
      E.br ℂ ((δ.logMatrix T).mulVec x) y + E.br ℂ x ((δ.logMatrix T).mulVec y) := by
  have hu := isUnit_iff_ne_zero.mpr hT.1
  have he (v : Vec s) : E.adjointMap ℂ (T.mulVec v) * T = T * E.adjointMap ℂ v := by
    rw [adjoint_conjugate E hT,mul_assoc,T.nonsing_inv_mul hu,mul_one]
  let v := T⁻¹.mulVec x
  have hv : T.mulVec v = x := by rw [show v = T⁻¹.mulVec x from rfl,mulVec_mulVec,T.mul_nonsing_inv hu,one_mulVec]
  have h := congrArg δ.mat (he v)
  rw [δ.mat_mul,δ.mat_mul,mat_adjoint,mat_adjoint,vec_mulVec,map_add,add_mul,he,hv] at h
  have h' : E.adjointMap ℂ ((δ.mat T).mulVec v) * T + E.adjointMap ℂ x * δ.mat T =
      δ.mat T * E.adjointMap ℂ v := by
    rw [add_right_comm] at h
    exact add_right_cancel h
  have ha : E.adjointMap ℂ v * T⁻¹ = T⁻¹ * E.adjointMap ℂ x := by
    rw [←hv,adjoint_conjugate E hT,←mul_assoc,←mul_assoc,T.nonsing_inv_mul hu,one_mul]
  have hb := congrArg (· * T⁻¹) h'
  simp only [add_mul,mul_assoc,T.mul_nonsing_inv hu,mul_one,ha] at hb
  rw [←mul_assoc (δ.mat T)] at hb
  have hc : (δ.mat T).mulVec v = (δ.logMatrix T).mulVec x := mulVec_mulVec _ _ _
  rw [hc] at hb
  have hh := congrArg (fun M : Mat s => M.mulVec y) hb.symm
  simpa only [ArithmeticDerivation.logMatrix,add_mulVec,←mulVec_mulVec,E.adjoint_mulVec] using hh

end
end ZilberPink.GroupRigidity
