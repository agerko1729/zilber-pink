import ZilberPink.CMExplicitNome
import ZilberPink.CMExplicitCayley

/-!
# Separation of quadratic points from the square lattice

The bounds allow the two discriminants to differ. The borderline
case is treated by keeping the integrality of the sum of the two
diagonal coefficients.
-/

namespace ZilberPink.Legendre.CM

noncomputable section

private theorem at_I_two {z : ℂ} {a b c : ℤ} {n : ℕ} (h : Equation n z a b c)
    (hz : z ≠ Complex.I) (hn : 6 ≤ n) (hn' : n ≤ 7) : 2 ≤ (a-c)^2+b^2 := by
  have he : (a+c)^2 = (n:ℤ) + ((a-c)^2+b^2) := by linarith only [h.discr]
  have hh := h.at_I_pos hz
  have ha := h.pos
  have hc := h.c_pos
  have hv : 3 ≤ a+c := by
    by_contra! hl
    have ht : a+c = 2 := by omega
    rw [ht] at he
    norm_num at he
    omega
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 3) hv 2
  norm_num at ht
  omega

theorem disk_separated {z : ℂ} {n m : ℕ} (hz : z ∈ Points n) (hi : z ≠ Complex.I)
    (hm : 7 ≤ m) (hn : n ≤ m) :
    (250/19)*‖Delta.nome (principal m)‖ < ‖disk z‖ := by
  obtain ⟨a,b,c,h⟩ := hz
  let r := ‖disk z‖
  let N := (↑((a-c)^2+b^2):ℝ)
  have he : N*(1-r^2)^2 = 4*r^2*n := h.disk_eq
  have hN : 1 ≤ N := by unfold N; exact_mod_cast h.at_I_pos hi
  have h₀ : 0 ≤ r := norm_nonneg _
  have hlo : (1-r^2)^2 ≤ 4*r^2*n :=
    (le_mul_of_one_le_left (sq_nonneg _) hN).trans_eq he
  by_contra! hr
  change r ≤ (250/19)*‖Delta.nome (principal m)‖ at hr
  have hr' : r ≤ 213/1000 := by linarith only [hr,Delta.norm_nome_seven hm]
  have hr₂ : r^2 ≤ (213/1000)^2 := pow_le_pow_left₀ h₀ hr' 2
  have hd : 91/100 ≤ (1-r^2)^2 := by
    have hh : 1-(213/1000)^2 ≤ 1-r^2 := by linarith only [hr₂]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hh 2)
  by_cases hm' : 8 ≤ m
  · have hu : r * Real.sqrt m ≤ 471/1000 := by
      linarith only [mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (m:ℝ)),Delta.norm_nome_eight hm']
    have ht := pow_le_pow_left₀ (mul_nonneg h₀ (Real.sqrt_nonneg _)) hu 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at ht
    linarith only [hd,hlo,ht,mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ m by exact_mod_cast hn) (sq_nonneg r)]
  have hn' : n ≤ 7 := by omega
  by_cases hl : n ≤ 5
  · linarith only [hd,hlo,hr₂,mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 5 by exact_mod_cast hl) (sq_nonneg r)]
  have hN' : 2 ≤ N := by unfold N; exact_mod_cast at_I_two h hi (by omega) hn'
  linarith only [he,hd,hr₂,mul_le_mul_of_nonneg_right hN' (sq_nonneg (1-r^2)),
    mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 7 by exact_mod_cast hn') (sq_nonneg r)]

end
end ZilberPink.Legendre.CM
