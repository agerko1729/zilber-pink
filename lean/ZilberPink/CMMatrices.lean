import ZilberPink.CMModular

/-!
# Integral fractional linear transformations of positive determinant
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section

abbrev MatZ := Matrix (Fin 2) (Fin 2) ℤ

def row (A : MatZ) (z : ℂ) (i : Fin 2) : ℂ := (A i 0 : ℂ) * z + A i 1

def frac (A : MatZ) (z : ℂ) : ℂ := row A z 0 / row A z 1

theorem row_ne {A : MatZ} {z : ℂ} (hA : 0 < A.det) (hz : 0 < z.im) : row A z 1 ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  have hz₀ : (A 1 0 : ℝ) * z.im = 0 := by simpa [row,Complex.mul_im] using hi
  have ha : A 1 0 = 0 := by exact_mod_cast (mul_eq_zero.mp hz₀).resolve_right hz.ne'
  have hb : A 1 1 = 0 := by simpa [row,ha] using he
  simp [Matrix.det_fin_two,ha,hb] at hA

theorem frac_im (A : MatZ) (z : ℂ) :
    (frac A z).im = (A.det : ℝ) * z.im / Complex.normSq (row A z 1) := by
  simp [frac,row,Complex.div_im,Complex.mul_im,Complex.mul_re,Matrix.det_fin_two]
  ring

theorem frac_pos {A : MatZ} {z : ℂ} (hA : 0 < A.det) (hz : 0 < z.im) : 0 < (frac A z).im := by
  rw [frac_im]
  exact div_pos (mul_pos (by exact_mod_cast hA) hz) (Complex.normSq_pos.mpr (row_ne hA hz))

theorem analytic_frac {A : MatZ} {z : ℂ} (hA : 0 < A.det) (hz : 0 < z.im) : AnalyticAt ℂ (frac A) z := by
  have hr (i) : AnalyticAt ℂ (fun t => row A t i) z :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact (hr 0).div (hr 1) (row_ne hA hz)

theorem row_mul (A : MatZ) {B : MatZ} {z : ℂ} (hB : 0 < B.det) (hz : 0 < z.im) (i : Fin 2) :
    row (A * B) z i = row A (frac B z) i * row B z 1 := by
  have hn := row_ne hB hz
  change _ = ((A i 0 : ℂ) * (row B z 0 / row B z 1) + A i 1) * row B z 1
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn]
  simp only [row,Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul]
  ring

theorem frac_mul (A : MatZ) {B : MatZ} {z : ℂ} (hB : 0 < B.det) (hz : 0 < z.im) :
    frac (A * B) z = frac A (frac B z) := by
  rw [frac,row_mul A hB hz,row_mul A hB hz,mul_div_mul_right _ _ (row_ne hB hz)]
  rfl

theorem frac_smul (g : SL(2,ℤ)) (z : ℍ) : frac g z = (↑(g • z) : ℂ) := by
  rw [coe_specialLinearGroup_apply]
  simp [frac,row]

theorem Modular.frac_mul {j : ℂ → ℂ} (h : Modular j) (g : SL(2,ℤ)) {B : MatZ} {z : ℂ}
    (hB : 0 < B.det) (hz : 0 < z.im) : j (frac ((g : MatZ) * B) z) = j (frac B z) := by
  rw [CM.frac_mul _ hB hz]
  let t : ℍ := ⟨frac B z,frac_pos hB hz⟩
  exact (congrArg j (frac_smul g t)).trans (h.action g t)

end
end ZilberPink.Legendre.CM
