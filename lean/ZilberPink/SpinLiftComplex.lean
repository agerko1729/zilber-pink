import ZilberPink.SpinSquareAction
import ZilberPink.LegendreRadical

/-!
# Complex special orthogonal maps on the ternary conic
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

def Standard (A : Mat 3) : Prop := ∀ v, quad (A.mulVec v) = quad v

theorem complex_ray (v : Vec 3) (h : quad v = 0) : ∃ u : Vec 2, v = sq u := by
  by_cases hv : v 2 = 0
  · have he : v 1 = 0 := by simpa [quad,hv] using h
    refine ⟨![Complex.sqrt (v 0),0],?_⟩
    funext i;fin_cases i <;> simp [sq,hv,he,Legendre.sqrt_sq]
  let t := Complex.sqrt (v 2)
  have ht : t^2 = v 2 := Legendre.sqrt_sq _
  have hn : t ≠ 0 := fun h => hv (by rw [←ht,h];simp)
  refine ⟨![v 1/t,t],?_⟩
  funext i;fin_cases i
  · change v 0 = (v 1/t)^2
    rw [div_pow,ht,eq_div_iff hv]
    exact sub_eq_zero.mp h
  · exact (div_mul_cancel₀ _ hn).symm
  exact ht.symm

variable {A : Square 3 ℂ}

private theorem Standard.diagonal (h : Standard A) (h₀ : A.col 0 = Pi.single 0 1)
    (h₂ : A.col 2 = Pi.single 2 1) :
    ∃ B : Square 2 ℂ, B.det^2 = 1 ∧ A = sym B := by
  have h₁ : quad (A.col 1) = -1 := by simpa [quad] using h (Pi.single 1 1)
  have ha : quad (Pi.single 0 1 + A.col 1) = -1 := by
    let v : Fin 3 → ℂ := Pi.single 0 1
    let w : Fin 3 → ℂ := Pi.single 1 1
    have hh := h (v+w)
    rw [mulVec_add] at hh
    simpa [v,w,h₀,quad] using hh
  have hb : quad (A.col 1 + Pi.single 2 1) = -1 := by
    let v : Fin 3 → ℂ := Pi.single 1 1
    let w : Fin 3 → ℂ := Pi.single 2 1
    have hh := h (v+w)
    rw [mulVec_add] at hh
    simpa [v,w,h₂,quad] using hh
  simp [quad] at ha hb h₁
  have hx : A 0 1 = 0 := by linear_combination hb - h₁
  have hz : A 2 1 = 0 := by linear_combination ha - h₁
  have hy : A 1 1 ^ 2 = 1 := by simpa [hx] using h₁
  let B : Square 2 ℂ := !![1,0;0,A 1 1]
  refine ⟨B,by simp [B,det_fin_two,hy],?_⟩
  ext i j
  fin_cases j
  · have he := congrFun h₀ i
    fin_cases i <;> simpa [sym,B] using he
  · fin_cases i <;> simp [sym,B,hx,hz]
  have he := congrFun h₂ i
  fin_cases i <;> simpa [sym,B,hy] using he

theorem Standard.lift (h : Standard A) (ha : A.det = 1) :
    ∃ B : Mat 2, B.det = 1 ∧ A = sym B := by
  have ht (i : Fin 3) : quad (A.col i) = quad (Pi.single i 1) := by simpa using h (Pi.single i 1)
  obtain ⟨x,hx⟩ := complex_ray (A.col 0) (by rw [ht];simp [quad])
  obtain ⟨y,hy⟩ := complex_ray (A.col 2) (by rw [ht];simp [quad])
  let B : Mat 2 := !![x 0,y 0;x 1,y 1]
  have hb : B.det^2 = 1 := by
    have he : quad (sq x + sq y) = B.det^2 := by simp [quad,sq,B,det_fin_two];ring
    rw [←he,←hx,←hy]
    let v : Vec 3 := Pi.single 0 1
    let w : Vec 3 := Pi.single 2 1
    have hh := h (v+w)
    rw [mulVec_add] at hh
    simpa [v,w,quad] using hh
  let R := sym B
  have hr : Standard R := fun v => by rw [show R = sym B from rfl,quad_action,hb,one_mul]
  have hd : IsUnit R.det := isUnit_iff_ne_zero.mpr (by
    rw [show R = sym B from rfl,sym_det]
    exact pow_ne_zero _ (by intro h;simp [h] at hb))
  let S := R⁻¹ * A
  have he : R*S = A := by rw [show S = R⁻¹*A from rfl,←mul_assoc,mul_nonsing_inv _ hd,one_mul]
  have hs : Standard S := by
    intro v
    rw [←hr (S.mulVec v),mulVec_mulVec,he,h]
  have hf (i : Fin 3) (hi : A.col i = R.col i) : S.col i = Pi.single i 1 := by
    change R⁻¹.mulVec (A.col i) = _
    rw [hi,←mulVec_single_one,mulVec_mulVec,nonsing_inv_mul _ hd,one_mulVec]
  obtain ⟨C,hc,he'⟩ := hs.diagonal
    (hf 0 (by rw [hx];funext i;fin_cases i <;> rfl)) (hf 2 (by rw [hy];funext i;fin_cases i <;> rfl))
  have heq : A = sym (B*C) := by rw [←he,he',sym_mul]
  have hp : (B*C).det^2 = 1 := by rw [det_mul,mul_pow,hb,hc,one_mul]
  refine ⟨B*C,?_,heq⟩
  rw [heq,sym_det,pow_succ,hp,one_mul] at ha
  exact ha

end
end ZilberPink.Fuchsian.SpinSquare
