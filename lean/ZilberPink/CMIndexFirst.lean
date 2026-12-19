import ZilberPink.CMIndexNorm

/-!
# The first two determinant tests determine the principal equation

If the constant coefficient k exceeds one, the first nonscalar
diagonal occurrence is at k. There is an occurrence at k+1
exactly when the discriminant is even.
-/

namespace ZilberPink.Legendre.CM

noncomputable section

variable {z : ℂ} {k N : ℕ} {p : ℤ}

theorem returns_first (hz : 0 < z.im) (he : z^2=p*z-k) (hk : 1 < k) : Returns k z :=
  returns_of_norm hz he hk 0 (by simp)

theorem Returns.lower (h : Returns N z) (hN : 0 < N) (hz : 0 < z.im) (he : z^2=p*z-k)
    (hk : 1 < k) (hp : p=0 ∨ p=1) : k ≤ N := by
  obtain ⟨d,e,he₀,hd⟩ := h.norm hN hz he
  have hi : 1 ≤ e^2 := sq_pos_of_ne_zero he₀
  have hh : 4*(k:ℤ)-1 ≤ 4*(N:ℤ) := by
    have hu := le_mul_of_one_le_right (show 0 ≤ 4*(k:ℤ)-1 by omega) hi
    rcases hp with rfl | rfl
    · linarith only [hu,hd,sq_nonneg d,hi]
    linarith only [hu,hd,sq_nonneg (2*d+e)]
  omega

private theorem square_ne_five (x : ℤ) : x^2 ≠ 5 := by
  intro h
  have h₀ : -3 < x := by nlinarith only [h,sq_nonneg (x+3)]
  have h₁ : x < 3 := by nlinarith only [h,sq_nonneg (x-3)]
  interval_cases x <;> norm_num at h

theorem returns_succ_iff (hz : 0 < z.im) (he : z^2=p*z-k) (hk : 1 < k)
    (hp : p=0 ∨ p=1) : Returns (k+1) z ↔ p=0 := by
  constructor
  · intro h
    rcases hp with ht | rfl
    · exact ht
    obtain ⟨d,e,h₀,hd⟩ := h.norm (by omega) hz he
    have hl : 1 ≤ e^2 := sq_pos_of_ne_zero h₀
    have hh : (2*d+e)^2+(4*(k:ℤ)-1)*e^2=4*((k:ℤ)+1) := by
      push_cast at hd
      linear_combination 4*hd
    have ht : e^2 = 1 := by
      by_contra hn
      have h' := mul_le_mul_of_nonneg_left (show 2 ≤ e^2 by omega) (show 0 ≤ 4*(k:ℤ)-1 by omega)
      linarith only [hh,h',sq_nonneg (2*d+e),show (2:ℤ) ≤ k by omega]
    rw [ht] at hh
    exact (square_ne_five (2*d+e) (by linarith only [hh])).elim
  intro h
  exact returns_of_norm hz he (by omega) 1 (by rw [h]; push_cast; ring)

end
end ZilberPink.Legendre.CM
