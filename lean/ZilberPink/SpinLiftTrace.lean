import ZilberPink.SpinLiftComplex
import ZilberPink.SpinLiftChange

/-!
# A nonzero square trace criterion for a rational spin lift
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

def retrieves {R : Type} [CommRing R] (A : Square 3 R) : Square 2 R :=
  !![2 * A 0 0 + 1 + A 1 1, A 0 1 + 2 * A 1 2;
     2 * A 1 0 + A 2 1, 2 * A 2 2 + 1 + A 1 1]

theorem retrieves_sym {B : Mat 2} (h : B.det = 1) :
    retrieves (sym B) = (2*B.trace) • B := by
  rw [det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [retrieves,sym,Matrix.trace,Fin.sum_univ_two]
  · linear_combination -h
  · ring
  · ring
  · linear_combination -h

theorem retrieves_rat (A : Square 3 ℚ) :
    retrieves (A.map (algebraMap ℚ ℂ)) = (retrieves A).map (algebraMap ℚ ℂ) := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [retrieves]

theorem sym_trace {B : Mat 2} (h : B.det = 1) : (sym B).trace + 1 = B.trace ^ 2 := by
  rw [det_fin_two] at h
  simp [sym,Matrix.trace,Fin.sum_univ_two,Fin.sum_univ_three]
  linear_combination -h

theorem Standard.rational_lift {A : RationalChange 3} (h : Standard A.l) (ha : A.l.det = 1)
    {t : ℚ} (ht : t ≠ 0) (he : A.l.trace + 1 = (t:ℂ)^2) : A ∈ squareChange.range := by
  obtain ⟨B,hb,hB⟩ := h.lift ha
  have hh : B.trace^2 = (t:ℂ)^2 := by rw [←sym_trace hb,←hB,he]
  obtain ⟨u,hu,heq⟩ : ∃ u : ℚ, u ≠ 0 ∧ (u:ℂ) = B.trace := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
    · exact ⟨t,ht,he.symm⟩
    exact ⟨-t,neg_ne_zero.mpr ht,by simp [he]⟩
  choose D hD using A.l_rat
  let E : Square 3 ℚ := D
  have hE : E.map (algebraMap ℚ ℂ) = A.l := Matrix.ext hD
  let C := (2*u)⁻¹ • retrieves E
  have hC : C.map (algebraMap ℚ ℂ) = B := by
    have hn : (2:ℂ)*B.trace ≠ 0 := by rw [←heq];exact mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr hu)
    rw [show C.map (algebraMap ℚ ℂ) = (2*(u:ℂ))⁻¹ • (retrieves E).map (algebraMap ℚ ℂ) by
      ext i j;simp [C],heq,←retrieves_rat,hE,hB,retrieves_sym hb,smul_smul,inv_mul_cancel₀ hn,one_smul]
  have hc : C.det ≠ 0 := by
    intro hz
    have hd : (C.map (algebraMap ℚ ℂ)).det = (algebraMap ℚ ℂ) C.det :=
      ((algebraMap ℚ ℂ).map_det C).symm
    rw [hC,hb,hz,map_zero] at hd
    exact one_ne_zero hd
  refine ⟨changeOfMatrix C hc,RationalChange.eq_of_left_eq ?_⟩
  change sym (C.map (algebraMap ℚ ℂ)) = A.l
  rw [hC,←hB]

def TraceSquare (A : Mat 3) : Prop := ∃ t : ℚ, t ≠ 0 ∧ (twist A).trace + 1 = (t:ℂ)^2

theorem TraceSquare.lift {A : RationalChange 3} (ht : TraceSquare A.l) (h : Standard A.l)
    (hd : A.l.det^2 = 1) : twistChange A ∈ squareChange.range := by
  have he : Standard (twistChange A).l := by
    intro v
    change quad ((twist A.l).mulVec v) = quad v
    rw [twist,smul_mulVec,quad_smul,h,hd,one_mul]
  have ha : (twistChange A).l.det = 1 := by
    change (twist A.l).det = 1
    rw [twist,det_smul,Fintype.card_fin,show A.l.det^3 * A.l.det = (A.l.det^2)^2 by ring,hd,one_pow]
  obtain ⟨t,ht,hv⟩ := ht
  exact he.rational_lift ha ht hv

end
end ZilberPink.Fuchsian.SpinSquare
