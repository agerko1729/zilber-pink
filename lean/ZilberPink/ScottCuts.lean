import ZilberPink.FrickeQuarter

/-!
# Small and large circles meet the tilted cuts in the correct order
-/

namespace ZilberPink.Scott

open Set Energy.Cut Energy.Hermitian

variable {P : Finset ℂ} {A : Axis} {u p : ℂ} {s h R r : ℝ}

theorem vertical_im (hx : A.x u = A.x p) :
    u.im - p.im = A.a.re * (A.y u - A.y p) := by
  have ha : A.a.re*A.a.re + A.a.im*A.a.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,A.unit,one_pow]
  simp only [Axis.x,Complex.mul_re] at hx
  simp only [Axis.y,Complex.mul_im]
  linear_combination -A.a.im * hx - (u.im-p.im) * ha

theorem small_safe (ha : 0 < A.a.re) (hs : s ≠ 0)
    (hg : ∀ q ∈ P, p ≠ q → h ≤ |A.x p - A.x q|)
    (hne : u ≠ p) (hd : dist u p < h) (him : 0 ≤ s * (u.im - p.im)) :
    u ∈ A.safe P s := by
  intro q hq
  by_cases he : A.x u = A.x q
  · right
    have hp : p = q := by
      by_contra hn
      have ht := A.dx u p
      rw [he,abs_sub_comm] at ht
      exact hd.not_ge ((hg q hq hn).trans ht)
    subst q
    rw [vertical_im he,mul_left_comm] at him
    have hh : 0 ≤ s * (A.y u - A.y p) := (mul_nonneg_iff_of_pos_left ha).mp him
    have hn : A.y u ≠ A.y p := by
      intro e
      exact hne (by rw [← A.point_xy u,he,e,A.point_xy])
    exact sub_pos.mp (mul_sub s _ _ ▸ lt_of_le_of_ne' hh (mul_ne_zero hs (sub_ne_zero.mpr hn)))
  exact .inl he

theorem large_safe (ha : 0 < A.a.re) (hs : |s| = 1)
    (hR : ∀ q ∈ P, ‖q‖ ≤ R) (hr : R < A.a.re * (‖u‖ - R))
    (him : 0 ≤ s*u.im) : u ∈ A.safe P s := by
  intro q hq
  by_cases he : A.x u = A.x q
  · right
    by_contra! hn
    have hneg : s * (A.y u - A.y q) ≤ 0 := by rw [mul_sub]; exact sub_nonpos.mpr hn
    have hy : |A.y u - A.y q| = -(s * (A.y u - A.y q)) := by
      rw [← abs_of_nonpos hneg,abs_mul,hs,one_mul]
    have hu := A.upper u q
    rw [he,sub_self,abs_zero,zero_add,hy,dist_eq_norm] at hu
    have hd : ‖u‖ - R ≤ -(s * (A.y u - A.y q)) := by
      linarith [norm_sub_norm_le u q,hR q hq]
    have hi := hr.trans_le (mul_le_mul_of_nonneg_left hd ha.le)
    rw [mul_neg,mul_left_comm,← vertical_im he,mul_sub] at hi
    have hb : s*q.im ≤ R := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,hs,one_mul]
      exact (Complex.abs_im_le_norm _).trans (hR q hq)
    linarith
  exact .inl he

theorem around_sub (p : ℂ) (r t : ℝ) : around p r t - p = around (0:ℝ) r t := by
  simp [around]

theorem around_crossings (A : Axis) (p : ℂ) (hr : 0 < r) :
    A.x (around p r (1/4)) = A.x p - A.a.re*r ∧
    A.x (around p r (3/4)) = A.x p + A.a.re*r := by
  have hx (t : ℝ) (ht : t = 1/4 ∨ t = 3/4) :
      A.x (around p r t) - A.x p = A.a.re * (around (0:ℝ) r t).re := by
    have hu := Fricke.circle_upper 0 hr (t := t) (by rcases ht with rfl|rfl <;> norm_num)
      (by rcases ht with rfl|rfl <;> norm_num)
    have hl := Fricke.circle_lower 0 hr (t := t) (by rcases ht with rfl|rfl <;> norm_num)
    unfold Axis.x
    rw [← Complex.sub_re,← mul_sub,around_sub,Complex.mul_re,le_antisymm hl hu,mul_zero,sub_zero]
  have h₁ := hx _ (.inl rfl)
  have h₂ := hx _ (.inr rfl)
  rw [Fricke.circle_left,zero_sub,mul_neg] at h₁
  rw [Fricke.circle_right,zero_add] at h₂
  constructor <;> linarith

end ZilberPink.Scott
