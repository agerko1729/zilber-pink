import ZilberPink.CorrespondencePointFrames
import ZilberPink.CorrespondencePointDescent
import ZilberPink.LegendreMatch

/-!
# An invertible traceless intertwiner matches the two periods
-/

namespace ZilberPink.Legendre.Coupled

open Coordinates HodgeSum UpperCharts
noncomputable section

variable {S R : Mat 2} {J : Submodule ℂ (Mat (2+2))}

theorem exists_hom (hS : S.det ≠ 0) (hR : R.det ≠ 0)
    (h : Relations (fun T U => block (rot S T) (rot R U) ∈ J)) :
    ∃ Y ∈ hom J, Y.det ≠ 0 := by
  obtain ⟨Y,hY,he⟩ := h.intertwiner
  have hs := isUnit_iff_ne_zero.mpr hS
  have hr := isUnit_iff_ne_zero.mpr hR
  refine ⟨R*Y*S⁻¹,?_,?_⟩
  · intro T U htu
    have hp := he (unrot S T) (unrot R U) (by simpa [rot_unrot hS,rot_unrot hR] using htu)
    have ht : rot S (freePart (unrot S T)) = freePart T := by rw [rot_free hS,rot_unrot hS]
    have hu : rot R (freePart (unrot R U)) = freePart U := by rw [rot_free hR,rot_unrot hR]
    rw [← ht,← hu]
    change R*Y*S⁻¹ * (S * freePart (unrot S T) * S⁻¹) =
      R * freePart (unrot R U) * R⁻¹ * (R*Y*S⁻¹)
    have hh (A : Mat 2) : S⁻¹ * (S*A) = A := by rw [← mul_assoc,S.nonsing_inv_mul hs,one_mul]
    have hk (A : Mat 2) : R⁻¹ * (R*A) = A := by rw [← mul_assoc,R.nonsing_inv_mul hr,one_mul]
    simp only [mul_assoc,hh,hk]
    rw [← mul_assoc Y,hp,mul_assoc]
  rw [Matrix.det_mul,Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hR hY) (S.isUnit_nonsing_inv_det hs).ne_zero

theorem match_of_hom {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (hg : block (rot (splitting a) (D (-1))) (rot (splitting b) (D (-1))) ∈ J)
    {Y : Mat 2} (hy : Y ∈ hom J) : Matches Y a b := by
  let S := splitting a
  let R := splitting b
  let C := R⁻¹*Y*S
  have hs := isUnit_iff_ne_zero.mpr (polarized ha).basis
  have hr := isUnit_iff_ne_zero.mpr (polarized hb).basis
  have h := hy _ _ hg
  rw [← rot_free (polarized ha).basis,← rot_free (polarized hb).basis] at h
  let T := freePart (D (-1))
  change Y*(S*T*S⁻¹) = R*T*R⁻¹*Y at h
  have hm : C*T = T*C := by
    have he := congrArg (fun X : Mat 2 => R⁻¹*X*S) h
    have hk (X : Mat 2) : R⁻¹ * (R*X) = X := by rw [← mul_assoc,R.nonsing_inv_mul hr,one_mul]
    simpa only [C,mul_assoc,hk,S.nonsing_inv_mul hs,mul_one] using he
  have hz : C 1 0 = 0 := by
    have he := congrArg (fun X : Mat 2 => X 1 0) hm
    simp [T,freePart,D,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two] at he
    linear_combination he / 4
  have hl : Y*S = R*C := by unfold C; rw [← mul_assoc,← mul_assoc,R.mul_nonsing_inv hr,one_mul]
  have h₀ := congrArg (fun X : Mat 2 => X 0 0) hl
  have h₁ := congrArg (fun X : Mat 2 => X 1 0) hl
  simp [S,R,splitting,frame,Matrix.mul_apply,Fin.sum_univ_two,hz] at h₀ h₁
  unfold Matches
  linear_combination h₀ - b * h₁

end
end ZilberPink.Legendre.Coupled
