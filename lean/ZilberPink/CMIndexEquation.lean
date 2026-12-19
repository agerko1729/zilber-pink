import ZilberPink.CMSeparateNorm

/-!
# Recovering the coefficients of the normalized principal equation
-/

namespace ZilberPink.Legendre.CM

noncomputable section

theorem principal_coeffs {m : ℕ} {u : ℂ} (hu : u ∈ Points m) :
    ∃ (k : ℕ) (p : ℤ), (p=0 ∨ p=1) ∧ 4*(k:ℤ) = m+p ∧
      (principal m)^2 = p*principal m-k := by
  obtain ⟨a,b,c,h⟩ := hu
  have hd : 4*(a*c)-b^2 = m := by rw [← mul_assoc]; exact h.discr
  have hb : b^2 % 4 = 0 ∨ b^2 % 4 = 1 := by
    rw [pow_two,Int.mul_emod]
    rcases show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega with hv | hv | hv | hv <;> simp [hv]
  let p : ℤ := (m%2:ℕ)
  let k := (m+1)/4
  have hp : p=0 ∨ p=1 := by unfold p; omega
  have he : 4*(k:ℤ) = m+p := by unfold k p; omega
  refine ⟨k,p,hp,he,?_⟩
  have ht : (p:ℂ)^2 = p := by rcases hp with h₀ | h₀ <;> simp [h₀]
  have hv : (↑(Real.sqrt m):ℂ)^2 = m := by rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  have hr : 4*(k:ℂ) = m+p := by
    simpa only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat] using congrArg (fun x : ℤ => (x:ℂ)) he
  have hs : principal m = ((p:ℂ) + Complex.I*Real.sqrt m)/2 := by
    unfold principal p
    rw [Int.cast_natCast]
  rw [hs]
  linear_combination ((↑(Real.sqrt m):ℂ)^2*Complex.I_sq - hv - ht + hr)/4

theorem principal_index_le {m n : ℕ} (h : principal m ∈ Points n) : m ≤ n := by
  obtain ⟨a,b,c,h⟩ := h
  have ha : (1:ℝ) ≤ a := by exact_mod_cast (show (1:ℤ) ≤ a from h.pos)
  have he := h.sqrt_eq
  rw [show (principal m).im=Real.sqrt m/2 by simp [principal]] at he
  have ht : Real.sqrt m ≤ Real.sqrt n := by
    linarith only [he,mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg (m:ℝ))]
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  exact_mod_cast hh

end
end ZilberPink.Legendre.CM
