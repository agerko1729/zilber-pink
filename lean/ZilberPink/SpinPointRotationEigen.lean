import ZilberPink.SpinPointRotationGrade

/-! The Cayley transform preserves the simple eigenline of a nonzero scaled grading. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3}
local notation "ι" => algebraMap ℚ ℂ

theorem Indices.grade_high (J : Indices a) (hB : B.det ≠ 0) {u v : Vec 3} (hn : v ≠ 0)
    (hp : v ∈ piece a B 1) (hu : (grade 0 a B).mulVec u = (2 : ℂ) • u) :
    ∃ t : ℂ, u = t • v := by
  have hm (i : Fin 3) : ((2 * a i - 0 : ℤ) : ℂ) * component B i u = 2 * component B i u := by
    have ht := congrArg (component B i) hu
    rw [map_smul,smul_eq_mul] at ht
    change B⁻¹.mulVec ((grade 0 a B).mulVec u) i = _ at ht
    rw [grade,mulVec_mulVec,←mul_assoc,←mul_assoc,B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB),
      one_mul,←mulVec_mulVec,mulVec_diagonal] at ht
    exact ht
  have hj : component B J.j u = 0 := by
    have h := hm J.j
    simp only [J.hj,mul_zero,sub_zero,Int.cast_zero,zero_mul] at h
    linear_combination -h / 2
  have hk : component B J.k u = 0 := by
    have h := hm J.k
    simp only [J.hk,mul_neg_one,sub_zero,Int.cast_neg,Int.cast_ofNat] at h
    linear_combination -h / 4
  obtain ⟨hi,h₁,h₂⟩ := J.top hB hn hp
  refine ⟨component B J.i u / component B J.i v, J.ext_vec hB ?_ ?_ ?_⟩
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hi]
  · rw [map_smul,hj,h₁,smul_zero]
  rw [map_smul,hk,h₂,smul_zero]

theorem cayley_eigen_iff {X : Mat 3} {c : ℂ} (hn : (1-X).det ≠ 0) (hc : 1-c ≠ 0) (u : Vec 3) :
    (cayley X).mulVec u = ((1+c)/(1-c)) • u ↔ X.mulVec u = c • u := by
  have hm : (1-X) * cayley X = 1+X := by
    rw [cayley,←mul_assoc,show (1-X)*(1+X) = (1+X)*(1-X) by noncomm_ring,mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),mul_one]
  have hi := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det (1-X)).mpr (isUnit_iff_ne_zero.mpr hn))
  rw [←hi.eq_iff,mulVec_mulVec,hm,mulVec_smul,add_mulVec,sub_mulVec,one_mulVec]
  constructor
  · intro h
    ext i
    have he := congrFun h i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at he ⊢
    rw [div_mul_eq_mul_div,eq_div_iff hc] at he
    linear_combination he / 2
  intro h
  rw [h]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [div_mul_eq_mul_div,eq_div_iff hc]
  ring

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
