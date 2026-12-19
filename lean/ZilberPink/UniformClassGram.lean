import ZilberPink.ADAEstimates
import ZilberPink.ACWMetric

/-! # The rows of the Hodge metric in a rescaled integral basis -/

namespace ZilberPink.Coordinates.UniformClass

open Matrix Module
open scoped ComplexOrder
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} (b : Basis (Fin r) ℂ (Vec r)) (f : Fin r → ℝ)

def rows : Mat r := fun i j => b i j

def gram (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) : Mat r :=
  diagonal (fun i => (f i : ℂ)⁻¹) * (rows b * weilForm w a Q B)

theorem rows_det : (rows b).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp
    (linearIndependent_rows_iff_isUnit.mp (show LinearIndependent ℂ (rows b).row from b.linearIndependent))).ne_zero

theorem fixed_det (hB : B.det ≠ 0) :
    (weilForm w a Q B).det = (weilForm w a Q 1).det := by
  unfold weilForm torusOperator
  simp only [inv_one,one_mul,mul_one,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  rw [mul_right_comm B.det,mul_inv_cancel₀ hB,one_mul]

theorem det_gram (hB : Polarized w a Q B) (hf : ∏ i, f i = 1) :
    (gram b f w a Q B).det = (rows b).det * (weilForm w a Q 1).det := by
  have hh : (∏ i, (f i:ℂ)) = 1 := by exact_mod_cast hf
  rw [gram,det_mul,det_diagonal,Finset.prod_inv_distrib,hh,inv_one,one_mul,det_mul,fixed_det hB.basis]

theorem nonzero (hB : Polarized w a Q B) : (rows b).det * (weilForm w a Q 1).det ≠ 0 := by
  rw [← fixed_det hB.basis]
  exact mul_ne_zero (rows_det b) ((isUnit_iff_isUnit_det _).mp (weil_posDef hB).isUnit).ne_zero

theorem entry (hB : Polarized w a Q B) (hr : ∀ i, star (b i) = b i) (i j : Fin r) :
    gram b f w a Q B i j = (f i:ℂ)⁻¹ * star ((weilForm w a Q B).mulVec (b i) j) := by
  let W := weilForm w a Q B
  have he : W.IsHermitian := (weil_posDef hB).isHermitian
  rw [gram,diagonal_mul]
  change _ * ((rows b * W) i j) = _ * star (W.mulVec (b i) j)
  congr 1
  simp only [mul_apply,rows,mulVec,dotProduct,star_sum,star_mul']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he.apply k j,show star (b i k) = b i k from congrFun (hr i) k,mul_comm]

theorem on_class (hB : Polarized w a Q B) (hw : w = 2*p) {u : Vec r} (hr : star u = u)
    (hu : u ∈ step a B p) (i : Fin r) :
    (gram b f w a Q B).mulVec u i = (f i:ℂ)⁻¹ * pairing Q u (b i) := by
  have he := (hB.piece_iff_steps p u).mpr ⟨hu,by rw [hr,show w-p = p by omega]; exact hu⟩
  rw [gram,← mulVec_mulVec,mulVec_diagonal,← mulVec_mulVec,weilForm,← mulVec_mulVec,weil_piece hB he,
    show 2*p-w = 0 by omega,_root_.zpow_zero,one_smul]
  change _ * dotProduct (b i) _ = _
  rw [dotProduct_transpose_mulVec,← pairing_eq_dotProduct]

end
end ZilberPink.Coordinates.UniformClass
