import ZilberPink.SpinJetNeutral
import ZilberPink.SpinInnerMoving

/-!
# Projective comparisons of highest columns
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

def rayMatch (v : ℂ → Vec 3) (R : Mat 3) (x y : ℂ) : Prop := ∃ c : ℂ, R.mulVec (v x) = c • v y

variable {v : ℂ → Vec 3} {R S : Mat 3} {t u z : ℂ}

theorem rayMatch.mul (h : rayMatch v R u z) (k : rayMatch v S t u) : rayMatch v (R*S) t z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨b*a,?_⟩
  rw [←mulVec_mulVec,hb,mulVec_smul,ha,smul_smul]

theorem rayMatch.reverse {R : RationalChange 3} (h : rayMatch v R.l t u) (hn : v t ≠ 0) :
    rayMatch v R.v u t := by
  obtain ⟨a,ha⟩ := h
  have hh := congrArg R.v.mulVec ha
  rw [mulVec_mulVec,R.vl,one_mulVec,mulVec_smul] at hh
  have he : a ≠ 0 := fun he => hn (by simpa only [he,zero_smul] using hh)
  exact ⟨a⁻¹,by rw [hh,smul_smul,inv_mul_cancel₀ he,one_smul]⟩

variable {F : ℂ → Mat 3} {j : Fin 3}

theorem high_ne_zero (h : (F t).det ≠ 0) : highColumn j F t ≠ 0 := by
  intro he
  have hd := ((F t).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h)).ne_zero
  apply hd
  exact det_eq_zero_of_column_eq_zero j fun k => congrFun he k

theorem rayMatch_iff_bridge (h : (F u).det ≠ 0) :
    rayMatch (highColumn j F) R t u ↔ ∀ i ≠ j, bridge F R t u i j = 0 := by
  have he : (F u).mulVec (R.mulVec (highColumn j F t)) = (bridge F R t u).col j := by
    rw [mulVec_mulVec];rfl
  have h₁ : (F u).mulVec (highColumn j F u) = (1 : Mat 3).col j := by
    change (F u * (F u)⁻¹).col j = _
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]
  constructor
  · rintro ⟨a,ha⟩ i hi
    have hh := congrArg (F u).mulVec ha
    rw [he,mulVec_smul,h₁] at hh
    simpa [col,Ne.symm hi] using congrFun hh i
  intro hm
  let a := bridge F R t u j j
  have hh : (F u).mulVec (R.mulVec (highColumn j F t)) = (F u).mulVec (a • highColumn j F u) := by
    rw [he,mulVec_smul,h₁]
    ext i
    by_cases hi : i = j
    · simp [hi,col,a]
    simp [Ne.symm hi,col,hm i hi]
  refine ⟨a,?_⟩
  have hn := congrArg (F u)⁻¹.mulVec hh
  rw [mulVec_mulVec _ _ (F u),mulVec_mulVec _ _ (F u),nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    one_mulVec,one_mulVec] at hn
  exact hn

end
end ZilberPink.Fuchsian.SpinSquare
