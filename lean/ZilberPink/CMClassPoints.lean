import ZilberPink.CMQuadratic
import ZilberPink.CMMatrices

/-!
# Upper half-plane roots of integral quadratic forms

The positive number $m$ is the negative of the discriminant.
The set of all roots of that discriminant includes imprimitive forms.
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section
open Coordinates.UpperCharts

structure Equation (m : ℕ) (z : ℂ) (a b c : ℤ) : Prop where
  upper : 0 < z.im
  pos : 0 < a
  root : (a : ℂ)*z^2 + b*z + c = 0
  discr : 4*a*c - b^2 = m

def Primitive (a b c : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c)

def Points (m : ℕ) : Set ℂ := {z | ∃ a b c, Equation m z a b c}

def primitivePoints (m : ℕ) : Set ℂ := {z | ∃ a b c, Equation m z a b c ∧ Primitive a b c}

def principal (m : ℕ) : ℂ := ((↑(m % 2) : ℂ) + Complex.I * Real.sqrt m) / 2

def formRoot (m : ℕ) (a b : ℤ) : ℂ := (-(b : ℂ) + Complex.I * Real.sqrt m) / (2*a)

variable {z : ℂ} {m : ℕ} {a b c : ℤ}

theorem Equation.mem (h : Equation m z a b c) : z ∈ Points m := ⟨a,b,c,h⟩

theorem primitivePoints_subset (m : ℕ) : primitivePoints m ⊆ Points m :=
  fun _ ⟨_,_,_,h,_⟩ => h.mem

theorem points_upper (h : z ∈ Points m) : 0 < z.im := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.upper

theorem points_quadratic (h : z ∈ Points m) : QuadraticSlope z := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨-b/a,-c/a,?_⟩
  have ha : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h.pos.ne'
  push_cast
  field_simp
  linear_combination h.root

private theorem positive_discr (hz : 0 < z.im) (ha : 0 < a)
    (hr : (a : ℂ)*z^2 + b*z + c = 0) :
    0 < 4*a*c-b^2 ∧ 2*(a:ℂ)*z+b = Complex.I * Real.sqrt (4*a*c-b^2 : ℤ) := by
  let D := 4*a*c-b^2
  let u := 2*(a:ℂ)*z+b
  have hu : 0 < u.im := by
    have ha' : (0 : ℝ) < a := Int.cast_pos.mpr ha
    simpa [u,Complex.mul_im,Complex.mul_re] using mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha') hz
  have hh : u*u = -(D : ℂ) := by
    unfold u D
    push_cast
    linear_combination 4*(a:ℂ)*hr
  have he : u.re = 0 := by
    have h := congrArg Complex.im hh
    simp only [Complex.mul_im,Complex.neg_im,Complex.intCast_im,neg_zero] at h
    exact (mul_eq_zero.mp (show u.re * u.im = 0 by linarith only [h])).resolve_right hu.ne'
  have hi : (D : ℝ) = u.im ^ 2 := by
    have h := congrArg Complex.re hh
    simp only [Complex.mul_re,he,zero_mul,Complex.neg_re,Complex.intCast_re] at h
    linarith only [h]
  have hD : 0 < D := Int.cast_pos.mp (hi.symm ▸ sq_pos_of_pos hu)
  refine ⟨hD,show u = Complex.I * Real.sqrt D from ?_⟩
  rw [hi,Real.sqrt_sq hu.le]
  exact Complex.ext (by simp [he]) (by simp)

theorem Equation.m_pos (h : Equation m z a b c) : 0 < m := by
  have hp := (positive_discr h.upper h.pos h.root).1
  rw [h.discr] at hp
  exact_mod_cast hp

theorem Equation.c_pos (h : Equation m z a b c) : 0 < c := by
  have hp := (positive_discr h.upper h.pos h.root).1
  exact pos_of_mul_pos_right (by linarith [sq_nonneg b] : 0 < 4*a*c) (mul_nonneg (by norm_num) h.pos.le)

theorem Equation.eq_root (h : Equation m z a b c) : z = formRoot m a b := by
  have he := (positive_discr h.upper h.pos h.root).2
  rw [h.discr,Int.cast_natCast] at he
  unfold formRoot
  apply (eq_div_iff (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr h.pos.ne'))).mpr
  linear_combination he

private theorem primitive_equation {a b c : ℤ} (hz : 0 < z.im) (ha : 0 < a)
    (hr : (a : ℂ)*z^2 + b*z + c = 0) : ∃ m, 0 < m ∧ z ∈ primitivePoints m := by
  by_cases h : Primitive a b c
  · let D := 4*a*c-b^2
    have hD : 0 < D := (positive_discr hz ha hr).1
    have he : Equation D.toNat z a b c := ⟨hz,ha,hr,(Int.toNat_of_nonneg hD.le).symm⟩
    exact ⟨_,he.m_pos,a,b,c,he,h⟩
  unfold Primitive at h
  push Not at h
  obtain ⟨p,hp,⟨a',ha'⟩,⟨b',hb'⟩,⟨c',hc'⟩⟩ := h
  have hp' : 1 < (p : ℤ) := by exact_mod_cast hp.one_lt
  have hh : 0 < a' := pos_of_mul_pos_right (ha' ▸ ha) (by omega)
  have hlt : a' < a := by rw [ha']; simpa using mul_lt_mul_of_pos_right hp' hh
  have hr' : (a' : ℂ)*z^2 + b'*z + c' = 0 := by
    rw [ha',hb',hc'] at hr
    push_cast at hr
    have he : (p : ℂ) * ((a' : ℂ)*z^2 + b'*z + c') = 0 := by linear_combination hr
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
  exact primitive_equation hz hh hr'
termination_by a.toNat
decreasing_by omega

theorem exists_primitivePoints (hz : 0 < z.im) (hq : QuadraticSlope z) :
    ∃ m, 0 < m ∧ z ∈ primitivePoints m := by
  obtain ⟨d,a,b,hd,he,_⟩ := integral_quadratic hz hq
  apply primitive_equation (b := -a) (c := -b) hz hd
  push_cast
  linear_combination he

end
end ZilberPink.Legendre.CM
