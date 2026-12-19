import ZilberPink.UpperCharts

/-!
# Traceless parts of two coupled rank-two Lie algebras
-/

namespace ZilberPink.Legendre.Coupled

open Coordinates
noncomputable section

def D (c : ℂ) : Mat 2 := !![1,0;0,c]
def N (a : ℂ) : Mat 2 := !![0,0;a,0]
def freePart (T : Mat 2) : Mat 2 := (2:ℂ) • T - T.trace • 1
def br (A B : Mat 2) : Mat 2 := A*B - B*A

theorem lower_projection (T : Mat 2) :
    br (D (-1)) (br (D (-1)) T) - (2:ℂ) • br (D (-1)) T = N (8*T 1 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [br,D,N,Matrix.vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

structure Relations (P : Mat 2 → Mat 2 → Prop) : Prop where
  grade : P (D (-1)) (D (-1))
  sub : ∀ {A B T U}, P A B → P T U → ∀ c : ℂ, P (A - c • T) (B - c • U)
  bracket : ∀ {A B T U}, P A B → P T U → P (br A T) (br B U)
  lower : ∀ {A B}, P A B → A 1 0 = 0 → B 1 0 = 0
  exists_lower : ∃ A B, P A B ∧ B 1 0 ≠ 0

variable {P : Mat 2 → Mat 2 → Prop}

theorem Relations.proportional (h : Relations P) :
    ∃ a c : ℂ, a ≠ 0 ∧ c ≠ 0 ∧ P (N a) (N (c*a)) ∧ ∀ T U, P T U → U 1 0 = c*T 1 0 := by
  obtain ⟨A,B,hm,hB⟩ := h.exists_lower
  have hA : A 1 0 ≠ 0 := mt (h.lower hm) hB
  let c := B 1 0 / A 1 0
  have hc : c * A 1 0 = B 1 0 := div_mul_cancel₀ _ hA
  refine ⟨8*A 1 0,c,mul_ne_zero (by norm_num) hA,div_ne_zero hB hA,?_,?_⟩
  · have hd := h.bracket h.grade hm
    have hl := h.sub (h.bracket h.grade hd) hd 2
    rw [lower_projection,lower_projection] at hl
    rwa [mul_left_comm,hc]
  intro T U hp
  have hv := h.lower (h.sub hp hm (T 1 0 / A 1 0)) (by simp [hA])
  change U 1 0 - (T 1 0 / A 1 0) * B 1 0 = 0 at hv
  rw [sub_eq_zero.mp hv]
  unfold c
  ring

theorem Relations.intertwiner (h : Relations P) :
    ∃ R : Mat 2, R.det ≠ 0 ∧ ∀ T U, P T U → R * freePart T = freePart U * R := by
  obtain ⟨a,c,ha,hc,hn,hl⟩ := h.proportional
  have hd (T U : Mat 2) (hu : P T U) : U 1 1-U 0 0 = T 1 1-T 0 0 := by
    have he := hl _ _ (h.bracket hu hn)
    simp [br,N,Matrix.vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two] at he
    apply mul_right_cancel₀ (mul_ne_zero hc ha)
    linear_combination he
  refine ⟨D c,by simpa [D,Matrix.det_fin_two] using hc,?_⟩
  intro T U hu
  have he := hd _ _ (h.bracket hu hn)
  simp [br,N,Matrix.vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two] at he
  have ht : T 0 1 = c * U 0 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) ha)
    linear_combination he
  have hd' : U 1 1 = T 1 1 - T 0 0 + U 0 0 := eq_add_of_sub_eq (hd _ _ hu)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D,freePart,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two,ht,hd',hl _ _ hu] <;> ring

end
end ZilberPink.Legendre.Coupled
