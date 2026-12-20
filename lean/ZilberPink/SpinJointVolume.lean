import ZilberPink.SpinJointAction
import ZilberPink.TransportForm

/-! The volume form determines the similitude multiplier of an intertwiner. -/

namespace ZilberPink.Fuchsian.SpinSquare.Joint

open Coordinates Matrix Module Function Set
noncomputable section
local notation "ι" => algebraMap ℚ ℂ

private def triple (x v y : Vec 3) : Mat 3 := fun i => ![x i,v i,y i]

private theorem triple_det (x v y : Vec 3) :
    dotProduct x ((hat v).mulVec y) = (triple x v y).det := by
  simp [det_fin_three,triple,hat,mulVec,dotProduct,Fin.sum_univ_three]
  ring

private theorem mul_triple (E : Mat 3) (x v y : Vec 3) :
    E * triple x v y = triple (E.mulVec x) (E.mulVec v) (E.mulVec y) := by
  ext i j
  fin_cases j <;> rfl

theorem hat_congruence (E : Mat 3) (v : Vec 3) :
    E.transpose * hat (E.mulVec v) * E = E.det • hat v := by
  have h (x y : Vec 3) :
      dotProduct x ((E.transpose * hat (E.mulVec v) * E).mulVec y) =
        dotProduct x ((E.det • hat v).mulVec y) := by
    rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm,
      triple_det,←mul_triple,det_mul,smul_mulVec,dotProduct_smul,smul_eq_mul,triple_det]
  ext i j
  simpa only [mulVec_single_one,single_one_dotProduct,col_apply] using h (Pi.single i 1) (Pi.single j 1)

private theorem hat_separates {T U : Mat 3} (h : ∀ v, T * hat v = U * hat v) : T = U := by
  ext i j
  fin_cases j
  · simpa [hat,mul_apply,Fin.sum_univ_three] using congrArg (fun A : Mat 3 => A i 2) (h ![0,1,0])
  · simpa [hat,mul_apply,Fin.sum_univ_three] using congrArg (fun A : Mat 3 => A i 0) (h ![0,0,1])
  simpa [hat,mul_apply,Fin.sum_univ_three] using congrArg (fun A : Mat 3 => A i 1) (h ![1,0,0])

theorem congruence {Q S : Square 3 ℚ} {E : Mat 3} (hq : IsUnit (Q.map ι).det)
    (hs : IsUnit (S.map ι).det) (he : ∀ v, E * op Q v = op S (E.mulVec v) * E) :
    E.transpose * S.map ι * E = E.det • Q.map ι := by
  have hh : E.transpose * S.map ι * E * (Q.map ι)⁻¹ = E.det • (1:Mat 3) := by
    apply hat_separates
    intro v
    rw [mul_assoc,show (Q.map ι)⁻¹ * hat v = op Q v from rfl,mul_assoc,he,
      ←mul_assoc,mul_assoc E.transpose,form_op hs,hat_congruence,smul_mul_assoc,one_mul]
  rw [←mul_one (E.transpose * S.map ι * E),←nonsing_inv_mul _ hq,←mul_assoc,hh,smul_mul_assoc,one_mul]

theorem det_ratio {Q S : Square 3 ℚ} {E : Mat 3} (hq : Q.det ≠ 0) (hn : E.det ≠ 0)
    (he : E.transpose * S.map ι * E = E.det • Q.map ι) :
    E.det = ((S.det / Q.det : ℚ) : ℂ) := by
  have hh := congrArg Matrix.det he
  rw [det_mul,det_mul,det_transpose,det_smul,Fintype.card_fin,
    show (Q.map ι).det = (Q.det:ℂ) from ((ι).map_det Q).symm,
    show (S.map ι).det = (S.det:ℂ) from ((ι).map_det S).symm] at hh
  rw [Rat.cast_div,eq_div_iff (Rat.cast_ne_zero.mpr hq)]
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination -hh

theorem scaled_pairing {Q S : Square 3 ℚ} {E : Mat 3} {c : ℂ}
    (h : E.transpose * S.map ι * E = c • Q.map ι) (x y : Vec 3) :
    pairing S (E.mulVec x) (E.mulVec y) = c * pairing Q x y := by
  rw [pairing_eq_dotProduct,pairing_eq_dotProduct,dotProduct_comm,←dotProduct_transpose_mulVec,
    mulVec_mulVec,mulVec_mulVec,h,smul_mulVec,dotProduct_smul,smul_eq_mul]

end
end ZilberPink.Fuchsian.SpinSquare.Joint
