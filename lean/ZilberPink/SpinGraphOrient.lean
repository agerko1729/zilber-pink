import ZilberPink.SpinGraphAxis

/-!
# Orientation and modular substitution on the projective conic
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter PlaneVariation Legendre
open scoped Topology MatrixGroups

private def minus : RationalChange 2 := changeOfMatrix !![-1,0;0,1] (by norm_num [det_fin_two])

variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3}
    (C : Realization V A) (i : Space P) (j : Fin 3) {e : RationalChange 3}

theorem exists_upper (he : SplitForm (e.pushPairing (V.Q i))) (hh : Conic (ray C i j e (coord i))) :
    ∃ g : RationalChange 3, SplitForm (g.pushPairing (V.Q i)) ∧ 0 < (raySlope C i j g (coord i)).im := by
  have hn : (raySlope C i j e (coord i)).im ≠ 0 := hh.2.2
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨squareChange minus * e,he.squareChange minus,?_⟩
    have hm (v : Vec 3) : (sym minus.l).mulVec v 1 = -v 1 ∧ (sym minus.l).mulVec v 2 = v 2 := by
      simp [minus,changeOfMatrix,mulVec,dotProduct,Fin.sum_univ_three,sym]
    unfold raySlope
    rw [ray_change,(hm _).1,(hm _).2,neg_div,Complex.neg_im]
    exact neg_pos.mpr h
  exact ⟨e,he,h⟩

private theorem sym_ratio (g : Mat 2) {v : Vec 3} (h : Conic v) {s : ℂ} (hs : v 1 / v 2 = s)
    (hn : g 1 0 * s + g 1 1 ≠ 0) :
    (sym g).mulVec v 1 / (sym g).mulVec v 2 = (g 0 0 * s + g 0 1) / (g 1 0 * s + g 1 1) := by
  have he : v = v 2 • axis s := by rw [←hs];exact h.axis
  have h₁ : (sym g).mulVec (axis s) 1 = (g 0 0 * s + g 0 1) * (g 1 0 * s + g 1 1) := by
    simp [axis,sym,mulVec,dotProduct,Fin.sum_univ_three];ring
  have h₂ : (sym g).mulVec (axis s) 2 = (g 1 0 * s + g 1 1)^2 := by
    simp [axis,sym,mulVec,dotProduct,Fin.sum_univ_three];ring
  rw [he,mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h₁,h₂]
  rw [mul_div_mul_left _ _ h.2.1,pow_two,mul_div_mul_right _ _ hn]

theorem ray_modular (g : SL(2,ℤ)) {t : ℂ} (h : Conic (ray C i j e t)) (ht : 0 < (raySlope C i j e t).im) :
    raySlope C i j (squareChange (CM.modularChange g) * e) t = CM.frac g (raySlope C i j e t) := by
  unfold raySlope
  rw [ray_change]
  exact sym_ratio _ h rfl (CM.row_ne (by rw [g.property]; exact zero_lt_one) ht)

end
end ZilberPink.Fuchsian.SpinSquare
