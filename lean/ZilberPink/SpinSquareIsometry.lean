import ZilberPink.SpinSquarePrimitive
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Integral isometries of the split ternary lattice
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

variable {A : Square 3 ℤ}

private theorem Isometry.diagonal (h : Isometry A) (h₀ : A.col 0 = Pi.single 0 1)
    (h₂ : A.col 2 = Pi.single 2 1) :
    ∃ B : Square 2 ℤ, B.det^2 = 1 ∧ A = sym B := by
  have h₁ : quad (A.col 1) = -1 := by simpa [quad] using h (Pi.single 1 1)
  have ha : quad (Pi.single 0 1 + A.col 1) = -1 := by
    let v : Fin 3 → ℤ := Pi.single 0 1
    let w : Fin 3 → ℤ := Pi.single 1 1
    have hh := h (v+w)
    rw [mulVec_add] at hh
    simpa [v,w,h₀,quad] using hh
  have hb : quad (A.col 1 + Pi.single 2 1) = -1 := by
    let v : Fin 3 → ℤ := Pi.single 1 1
    let w : Fin 3 → ℤ := Pi.single 2 1
    have hh := h (v+w)
    rw [mulVec_add] at hh
    simpa [v,w,h₂,quad] using hh
  simp [quad] at ha hb h₁
  have hx : A 0 1 = 0 := by linear_combination hb - h₁
  have hz : A 2 1 = 0 := by linear_combination ha - h₁
  have hy : A 1 1 ^ 2 = 1 := by simpa [hx] using h₁
  let B : Square 2 ℤ := !![1,0;0,A 1 1]
  refine ⟨B,by simp [B,det_fin_two,hy],?_⟩
  ext i j
  fin_cases j
  · have he := congrFun h₀ i
    fin_cases i <;> simpa [sym,B] using he
  · fin_cases i <;> simp [sym,B,hx,hz]
  have he := congrFun h₂ i
  fin_cases i <;> simpa [sym,B,hy] using he

theorem Isometry.decompose (h : Isometry A) :
    ∃ (u : ℤ) (B : Square 2 ℤ), u^2 = 1 ∧ B.det^2 = 1 ∧ A = u • sym B := by
  obtain ⟨u,B,hu,hb,h₀,h₂⟩ := h.frame
  let R := u • sym B
  have hr : Isometry R := by
    intro v
    rw [show R = u • sym B from rfl,smul_mulVec,quad_smul,quad_action,hu,hb,one_mul,one_mul]
  have ht : R.det^2 = 1 := by
    simp only [R,det_smul,Fintype.card_fin,sym_det,mul_pow,←pow_mul]
    rw [show 3*2 = 2*3 by decide,pow_mul,pow_mul,hu,hb]
    simp
  have hd : IsUnit R.det := IsUnit.of_mul_eq_one R.det (by rw [←pow_two,ht])
  let S := R⁻¹ * A
  have he : R*S = A := by rw [show S = R⁻¹*A from rfl,←mul_assoc,mul_nonsing_inv _ hd,one_mul]
  have hs : Isometry S := by
    intro v
    rw [←hr (S.mulVec v),mulVec_mulVec,he,h]
  have hf (i : Fin 3) (hi : A.col i = R.col i) : S.col i = Pi.single i 1 := by
    change R⁻¹.mulVec (A.col i) = _
    rw [hi,←mulVec_single_one,mulVec_mulVec,nonsing_inv_mul _ hd,one_mulVec]
  obtain ⟨C,hc,he'⟩ := hs.diagonal (hf 0 h₀) (hf 2 h₂)
  refine ⟨u,B*C,hu,by rw [det_mul,mul_pow,hb,hc,one_mul],?_⟩
  rw [←he,he',sym_mul,←smul_mul_assoc]

end
end ZilberPink.Fuchsian.SpinSquare
