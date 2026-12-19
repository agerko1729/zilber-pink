import ZilberPink.CMShiftExactDistance

/-!
# Explicit separation of a principal period from other quadratic periods
-/

namespace ZilberPink.Legendre.CM

open Complex
noncomputable section

private theorem mod_four {m : ℕ} {u : ℂ} (h : u ∈ Points m) :
    m % 4 = 0 ∨ m % 4 = 3 := by
  obtain ⟨a,b,c,h⟩ := h
  have hd : 4*(a*c)-b^2 = m := by rw [← mul_assoc]; exact h.discr
  have hb : b^2 % 4 = 0 ∨ b^2 % 4 = 1 := by
    rw [pow_two,Int.mul_emod]
    rcases show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega with hv | hv | hv | hv <;> simp [hv]
  omega

private theorem index_near {n m : ℕ} (hm : 7 ≤ m) (hle : n ≤ m)
    (he : ((m:ℝ)-1)*(Real.sqrt m - Real.sqrt n) < 2 * Real.sqrt n) : m < n+4 := by
  have h₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ := Real.sqrt_pos.2 h₀
  have h₂ := Real.sqrt_nonneg (n:ℝ)
  have h₃ := Real.sqrt_le_sqrt (Nat.cast_le.mpr hle : (n:ℝ) ≤ m)
  have ht : (m:ℝ)*(Real.sqrt m - Real.sqrt n) < Real.sqrt m + Real.sqrt n := by linarith only [he]
  have hu : (m:ℝ)*((m:ℝ)-n) < 4*m := calc
    _ = (m:ℝ)*(Real.sqrt m - Real.sqrt n)*(Real.sqrt m + Real.sqrt n) := by
      rw [mul_assoc,mul_comm (Real.sqrt m - Real.sqrt n),← sq_sub_sq,Real.sq_sqrt h₀.le,Real.sq_sqrt (Nat.cast_nonneg _)]
    _ < (Real.sqrt m + Real.sqrt n)^2 := by
      rw [pow_two]
      exact mul_lt_mul_of_pos_right ht (add_pos_of_pos_of_nonneg h₁ h₂)
    _ ≤ (2*Real.sqrt m)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [h₃]) _
    _ = 4*m := by rw [mul_pow,Real.sq_sqrt h₀.le]; ring
  rw [mul_comm 4] at hu
  exact_mod_cast (show (m:ℝ) < (n:ℝ)+4 by linarith only [lt_of_mul_lt_mul_left hu h₀.le])

theorem eq_principal_of_close {m n : ℕ} {w : ℂ} (hm : 7 ≤ m) (hn : n ≤ m)
    (hp : principal m ∈ Points m) (hw : w ∈ Points n)
    (hr : diskDist (principal m) w * m < 1) : w = principal m := by
  obtain ⟨a,b,c,h⟩ := hw
  let z := principal m
  have he : z.im = Real.sqrt m / 2 := by simp [z,principal]
  have hm' : (7:ℝ) ≤ m := Nat.cast_le.mpr hm
  have ha : (1:ℝ) ≤ a := by exact_mod_cast (show (1:ℤ) ≤ a from h.pos)
  have hy : 2*(a:ℝ)*w.im ≤ 2*z.im := by
    rw [← h.sqrt_eq,he]
    linarith only [Real.sqrt_le_sqrt (Nat.cast_le.mpr hn : (n:ℝ) ≤ m)]
  have hd : ((m:ℝ)-1)*‖z-w‖ < 2*w.im := diskDist_lt (points_upper hp) h.upper hr
  have hy' : ((m:ℝ)-1)*(z.im-w.im) < 2*w.im := by
    rw [← sub_im]
    exact (mul_le_mul_of_nonneg_left (im_le_norm _) (by linarith only [hm'])).trans_lt hd
  have h₁ : a = 1 := by
    by_contra ht
    have ha' : (2:ℝ) ≤ a := by exact_mod_cast (show (2:ℤ) ≤ a by have := h.pos; omega)
    have hh : w.im ≤ z.im-w.im := by linarith only [hy,mul_le_mul_of_nonneg_right ha' h.upper.le]
    linarith only [hy',mul_le_mul_of_nonneg_left hh (by linarith only [hm'] : 0 ≤ (m:ℝ)-1),
      mul_le_mul_of_nonneg_right hm' h.upper.le,h.upper]
  subst a
  have hb : w.im = Real.sqrt n / 2 := by have := h.sqrt_eq; norm_num at this; linarith only [this]
  have hi : m < n+4 := index_near hm hn (by rw [he,hb] at hy'; linarith only [hy'])
  have hu : ‖z-w‖ < 1/2 := by
    rw [Int.cast_one,mul_one,he] at hy
    have h₂ : Real.sqrt m < ((m:ℝ)-1)/2 := by
      rw [Real.sqrt_lt (Nat.cast_nonneg _) (by linarith only [hm'])]
      nlinarith only [hm',sq_nonneg ((m:ℝ)-7)]
    apply lt_of_mul_lt_mul_left _ (by linarith only [hm'] : 0 ≤ (m:ℝ)-1)
    linarith only [hd,hy,h₂]
  have hk : -b = (m%2:ℕ) := by
    have hx := (abs_re_le_norm (z-w)).trans_lt hu
    rw [abs_lt,sub_re,h.eq_root] at hx
    simp [z,principal,formRoot] at hx
    have h₃ : -(1:ℝ) < (m%2:ℕ) + (b:ℝ) := by linarith only [hx.1]
    have h₄ : (↑(m%2):ℝ) + b < 1 := by linarith only [hx.2]
    have h₅ : -(1:ℤ) < (m%2:ℕ) + b := by
      apply (Int.cast_lt (R := ℝ)).mp
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_neg,Int.cast_one] using h₃
    have h₆ : (↑(m%2):ℤ) + b < 1 := by
      apply (Int.cast_lt (R := ℝ)).mp
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_one] using h₄
    omega
  have hn' : n = m := by
    have hv := mod_four hp
    have hd' := h.discr
    rcases show b = 0 ∨ b = -1 by omega with h₃ | h₃ <;> rw [h₃] at hd' <;> norm_num at hd' <;> omega
  rw [h.eq_root,formRoot,hn',principal,← Int.cast_neg,hk,Int.cast_natCast,Int.cast_one,mul_one]

end
end ZilberPink.Legendre.CM
