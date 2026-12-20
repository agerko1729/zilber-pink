import ZilberPink.Hodge

/-! Generation of the determinant-one matrices by the two families of shears. -/

namespace ZilberPink.Legendre.NeatMarker

open Coordinates
noncomputable section

def shear (x : ℂ) : Mat 2 := !![1,x;0,1]
def lower (x : ℂ) : Mat 2 := !![1,0;x,1]

private theorem factors (A : Mat 2) (h : A.det = 1) (hn : A 0 1 ≠ 0) :
    A = lower ((A 1 1 - 1) / A 0 1) * shear (A 0 1) * lower ((A 0 0 - 1) / A 0 1) := by
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear,lower,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp
  all_goals first | (solve | ring) | linear_combination -h

theorem of_shears (S : Set (Mat 2)) (σ : ℂ →+* ℂ)
    (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (hu : ∀ x, σ x = x → shear x ∈ S) (hl : ∀ x, σ x = x → lower x ∈ S)
    (A : Mat 2) (h : A.det = 1) (hr : A.map σ = A) : A ∈ S := by
  have hf (T : Mat 2) (ht : T.det = 1) (he : T.map σ = T) (hn : T 0 1 ≠ 0) : T ∈ S := by
    have hp (i j : Fin 2) : σ (T i j) = T i j := congrFun (congrFun he i) j
    rw [factors T ht hn]
    exact hm _ (hm _ (hl _ (by simp [hp])) _ (hu _ (hp _ _))) _ (hl _ (by simp [hp]))
  by_cases hn : A 0 1 ≠ 0
  · exact hf A h hr hn
  push Not at hn
  have he : (shear 1).map σ = shear 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear]
  have ht : A * shear 1 ∈ S := hf _ (by rw [Matrix.det_mul,h];simp [shear,Matrix.det_fin_two])
    (by rw [Matrix.map_mul,hr,he]) (by
      simp [Matrix.mul_apply,Fin.sum_univ_two,shear,hn]
      intro ha
      simp [Matrix.det_fin_two,ha,hn] at h)
  have hs : shear 1 * shear (-1) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,shear]
  have := hm _ ht _ (hu (-1) (by simp))
  rwa [mul_assoc,hs,mul_one] at this

end
end ZilberPink.Legendre.NeatMarker
