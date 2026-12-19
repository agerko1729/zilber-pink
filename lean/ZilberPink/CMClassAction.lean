import ZilberPink.CMClassPoints

/-!
# Changing the basis of a positive definite quadratic form
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section
variable {z : ℂ} {m : ℕ} {a b c : ℤ}

def leading (a b c : ℤ) (g : SL(2,ℤ)) : ℤ := a*(g 1 1)^2 - b*(g 1 1)*(g 1 0) + c*(g 1 0)^2
def middle (a b c : ℤ) (g : SL(2,ℤ)) : ℤ :=
  -2*a*(g 1 1)*(g 0 1) + b*((g 1 1)*(g 0 0) + (g 0 1)*(g 1 0)) - 2*c*(g 1 0)*(g 0 0)
def trailing (a b c : ℤ) (g : SL(2,ℤ)) : ℤ := a*(g 0 1)^2 - b*(g 0 1)*(g 0 0) + c*(g 0 0)^2

theorem Equation.act (h : Equation m z a b c) (g : SL(2,ℤ)) :
    Equation m (frac g z) (leading a b c g) (middle a b c g) (trailing a b c g) := by
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  have hd : 4*leading a b c g * trailing a b c g - (middle a b c g)^2 = m := by
    calc
      _ = (g : MatZ).det ^ 2 * (4*a*c-b^2) := by
        rw [Matrix.det_fin_two]
        unfold leading middle trailing
        ring
      _ = _ := by rw [g.property,one_pow,one_mul,h.discr]
  have hm : (0 : ℤ) < m := by exact_mod_cast h.m_pos
  have ha : 0 < leading a b c g := by
    have he : 4*a*leading a b c g = (2*a*(g 1 1)-b*(g 1 0))^2 + (m:ℤ)*(g 1 0)^2 := by
      rw [← h.discr]
      unfold leading
      ring
    have hn : 0 ≤ 4*a*leading a b c g := by rw [he]; positivity
    have hp := nonneg_of_mul_nonneg_right hn (mul_pos (by norm_num) h.pos)
    refine lt_of_le_of_ne hp fun hh => ?_
    rw [← hh,mul_zero,zero_mul,zero_sub] at hd
    exact hm.not_ge (hd ▸ neg_nonpos.mpr (sq_nonneg _))
  refine ⟨frac_pos hg h.upper,ha,?_,hd⟩
  let w := frac g z
  let u := (g 1 1:ℂ)*w - g 0 1
  let v := (g 0 0:ℂ) - (g 1 0)*w
  have he : u = z*v := by
    have he : w * row g z 1 = row g z 0 := div_mul_cancel₀ _ (row_ne hg h.upper)
    unfold u v
    unfold row at he
    linear_combination he
  calc
    _ = (a:ℂ)*u^2 + b*u*v + c*v^2 := by
      unfold leading middle trailing u v w
      push_cast
      ring
    _ = 0 := by rw [he]; linear_combination v^2 * h.root

theorem points_frac (h : z ∈ Points m) (g : SL(2,ℤ)) : frac g z ∈ Points m := by
  obtain ⟨_,_,_,h⟩ := h
  exact (h.act g).mem

theorem Modular.frac {j : ℂ → ℂ} (h : Modular j) (g : SL(2,ℤ)) (hz : 0 < z.im) : j (CM.frac g z) = j z :=
  (congrArg j (frac_smul g ⟨z,hz⟩)).trans (h.action g ⟨z,hz⟩)

def trans (k : ℤ) : SL(2,ℤ) := ⟨!![1,k;0,1],by simp [Matrix.det_fin_two]⟩

theorem frac_trans (k : ℤ) (z : ℂ) : frac (trans k) z = z + k := by simp [frac,row,trans]

theorem Equation.shift (h : Equation m z a b c) (k : ℤ) :
    Equation m (z+k) a (b-2*a*k) (a*k^2-b*k+c) := by
  refine ⟨by simpa using h.upper,h.pos,?_,?_⟩
  · push_cast
    linear_combination h.root
  · linear_combination h.discr

theorem Equation.swap (h : Equation m z a b c) : Equation m (-1/z) c (-b) a := by
  simpa [frac,row,leading,middle,trailing,ModularGroup.S] using h.act ModularGroup.S

theorem Equation.dilate (h : Equation m z a b c) {p : ℕ} (hp : 0 < p) {d : ℤ} (hd : a = (p : ℤ)*d) :
    Equation m ((p:ℂ)*z) d b (p*c) := by
  have ha := h.pos
  have hr := h.root
  have he := h.discr
  rw [hd] at ha hr he
  refine ⟨?_,pos_of_mul_pos_right ha (by exact_mod_cast hp.le),?_,?_⟩
  · simpa using mul_pos (Nat.cast_pos.mpr hp : (0 : ℝ) < p) h.upper
  · push_cast at hr ⊢
    linear_combination (p:ℂ)*hr
  · linear_combination he

end
end ZilberPink.Legendre.CM
