import ZilberPink.SpinSquareAction
import Mathlib.Data.Int.GCD

/-!
# The integral rays of the ternary conic
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

private theorem origin {x y z : ℤ} (h : x*z = y^2) :
    ∃ u a b : ℤ, x = u*a^2 ∧ y = u*a*b ∧ z = u*b^2 := by
  by_cases hx : x = 0
  · subst x
    have : y = 0 := by simpa using h.symm
    exact ⟨z,0,1,by simp,by simp [this],by simp⟩
  obtain ⟨g,a,b,hg,hd,he,hf⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx)
  have ha : a ≠ 0 := by intro h;exact hx (by rw [he,h,zero_mul])
  have hi : (g:ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [he,hf] at h
  have hz : a*z = b^2*g := by
    apply mul_right_cancel₀ hi
    linear_combination h
  have hab : IsCoprime a (b^2) := (Int.isCoprime_iff_gcd_eq_one.mpr hd).pow_right
  obtain ⟨u,hu⟩ := hab.dvd_of_dvd_mul_left (show a ∣ b^2*g from ⟨z,hz.symm⟩)
  rw [hu] at he hf hz
  refine ⟨u,a,b,by rw [he];ring,by rw [hf];ring,?_⟩
  apply mul_left_cancel₀ ha
  linear_combination hz

theorem integral_ray (v : Fin 3 → ℤ) (h : quad v = 0) :
    ∃ (u : ℤ) (w : Fin 2 → ℤ), v = u • sq w := by
  obtain ⟨u,a,b,hx,hy,hz⟩ := origin (sub_eq_zero.mp h)
  refine ⟨u,![a,b],?_⟩
  funext i
  fin_cases i
  · exact hx
  · exact hy.trans (mul_assoc _ _ _)
  exact hz

theorem pair_units (u v e : ℤ) (h : u*v*e^2 = 1) : u^2 = 1 ∧ v = u ∧ e^2 = 1 := by
  have he : e^2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (show e^2*(u*v) = 1 by rw [mul_comm,h]) with ha|ha
    · exact ha
    exact ((sq_nonneg e).not_gt (by rw [ha];norm_num)).elim
  rw [he,mul_one] at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [he]

variable (A : Square 3 ℤ)

def Isometry : Prop := ∀ v, quad (A.mulVec v) = quad v

theorem Isometry.frame {A : Square 3 ℤ} (h : Isometry A) :
    ∃ (u : ℤ) (B : Square 2 ℤ), u^2 = 1 ∧ B.det^2 = 1 ∧
      A.col 0 = (u • sym B).col 0 ∧ A.col 2 = (u • sym B).col 2 := by
  have ht (i : Fin 3) : quad (A.col i) = quad (Pi.single i 1) := by
    simpa using h (Pi.single i 1)
  obtain ⟨u,x,hx⟩ := integral_ray (A.col 0) (by rw [ht];simp [quad])
  obtain ⟨v,y,hy⟩ := integral_ray (A.col 2) (by rw [ht];simp [quad])
  let B : Square 2 ℤ := !![x 0,y 0;x 1,y 1]
  have he : quad (u • sq x + v • sq y) = u*v*B.det^2 := by
    simp [quad,sq,B,det_fin_two]
    ring
  have hg : quad (A.col 0 + A.col 2) = 1 := by
    let v : Fin 3 → ℤ := Pi.single 0 1
    let w : Fin 3 → ℤ := Pi.single 2 1
    have hh := h (v+w)
    rw [mulVec_add] at hh
    simpa [v,w,quad] using hh
  rw [hx,hy,he] at hg
  obtain ⟨hu,hv,hb⟩ := pair_units u v B.det hg
  refine ⟨u,B,hu,hb,?_,?_⟩
  · rw [hx]
    funext i;fin_cases i <;> rfl
  rw [hy,hv]
  funext i;fin_cases i <;> rfl

end
end ZilberPink.Fuchsian.SpinSquare
