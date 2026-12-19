import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix Unitary
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A D : Matrix I I ℂ}

/-- Adding the identity shifts each nonnegative eigenvalue by one. -/
theorem det_add_one (h : A.PosSemidef) :
    ‖(1 + A).det‖ = ∏ i, (1 + h.1.eigenvalues i) := by
  conv_lhs => rw [h.1.spectral_theorem,conjStarAlgAut_apply,det_one_add_mul_comm,← mul_assoc,
    coe_star_mul_self,one_mul,← diagonal_one,diagonal_add,det_diagonal]
  rw [norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  change ‖(1:ℂ)+(h.1.eigenvalues i:ℂ)‖ = _
  have hi : 0 ≤ 1 + h.1.eigenvalues i := by linarith [h.eigenvalues_nonneg i]
  rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hi]

theorem one_le_det (h : A.PosSemidef) : 1 ≤ ‖(1+A).det‖ := by
  rw [det_add_one h]
  exact Finset.one_le_prod fun i _ => le_add_of_nonneg_right (h.eigenvalues_nonneg i)

theorem unit_det (h : A.PosDef) : IsUnit A.det := (isUnit_iff_isUnit_det _).mp h.isUnit

/-- Monotonicity of the determinant on positive definite matrices. -/
theorem det_mono (h : A.PosDef) (g : (D-A).PosSemidef) : ‖A.det‖ ≤ ‖D.det‖ := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp g.nonneg
  rw [star_eq_conjTranspose] at hB
  have hd : D = A * (1+(A⁻¹*Bᴴ)*B) := by
    rw [mul_add,mul_one,← mul_assoc,← mul_assoc,mul_nonsing_inv _ (unit_det h),one_mul,← hB]
    abel
  rw [hd,det_mul,norm_mul,det_one_add_mul_comm,← mul_assoc]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_det (h.inv.posSemidef.mul_mul_conjTranspose_same B))

theorem inv_le_one (h : A.PosSemidef) : (1 - (1+A)⁻¹).PosSemidef := by
  let B := 1+A
  have hb : B.PosDef := PosDef.one.add_posSemidef h
  have ha : (B*B-B).PosSemidef := by
    rw [show B*B-B = A + A*Aᴴ by rw [h.1.eq];unfold B;noncomm_ring]
    exact h.add (posSemidef_self_mul_conjTranspose A)
  have he := ha.mul_mul_conjTranspose_same B⁻¹
  rw [hb.inv.isHermitian.eq,mul_sub,← mul_assoc,nonsing_inv_mul _ (unit_det hb),one_mul,
    sub_mul,mul_nonsing_inv _ (unit_det hb),one_mul] at he
  exact he

end
end ZilberPink.GramLeak
