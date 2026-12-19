import ZilberPink.DiskObstructionBox

/-!
# Comparing elimination costs to the loss in the first rows
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

variable {a b m q N : ℝ}

theorem exists_rows (ha : 128 ≤ a) (hm : a^3 < m) :
    ∃ q : ℕ, 0 < q ∧ q*a^3 ≤ m ∧ m ≤ 2*q*a^3 := by
  have hp : 0 < a^3 := by positivity
  have h : 1 ≤ m/a^3 := (one_le_div hp).mpr hm.le
  let k := ⌊m/a^3⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa using h)
  refine ⟨k,hk,(le_div_iff₀ hp).mp (Nat.floor_le (by linarith)), (div_le_iff₀ hp).mp ?_⟩
  have := Nat.lt_floor_add_one (m/a^3)
  have h' : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem saving (ha : 128 ≤ a) (hb : 1 ≤ b) (hm : 0 < m)
    (hq : q*a^3 ≤ m) :
    q*(b*a^16)-m*(b*a^14) ≤ -(m*b*a^14/2) ∧ -(m*b*a^14/2) < -(m*b) := by
  have h₁ : q*(b*a^16) ≤ m*b*a^13 := by
    calc
      _ = (q*a^3)*(b*a^13) := by ring
      _ ≤ m*(b*a^13) := by gcongr
      _ = _ := by ring
  have h₂ : 2*(m*b*a^13) ≤ m*b*a^14 := by
    calc
      _ ≤ a*(m*b*a^13) := by gcongr; linarith
      _ = _ := by ring
  have h₃ : 2 < a^14 := by
    have h := pow_le_pow_right₀ (show 1 ≤ a by linarith) (show 1 ≤ 14 by omega)
    rw [pow_one] at h
    linarith
  have h₄ := mul_lt_mul_of_pos_left h₃ (show 0 < m*b by positivity)
  constructor <;> linarith only [h₁,h₂,h₄]

theorem unit_cost (ha : 128 ≤ a) :
    4*m^2+2*m*(m+m*a^4) ≤ (2*m^2)*a^16 := by
  have hA : 1 ≤ a := by linarith
  have h₁ : 1 ≤ a^4 := one_le_pow₀ hA
  have h₂ : 4*a^4 ≤ a^16 := calc
    _ ≤ a*a^4 := by gcongr; linarith
    _ = a^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ hA (by omega)
  have h₃ := mul_le_mul_of_nonneg_left (show 3+a^4 ≤ a^16 by linarith) (sq_nonneg m)
  linarith only [h₃]

theorem determinant_saving (ha : 128 ≤ a) (hb : 1 ≤ b) (hm : 0 < m)
    (hN : 8*N ≤ a) (hq : m ≤ 2*q*a^3) :
    4*m^2 + 2*m*(m+m*(a^4+4*N*b)) - q*(m*b*a^14/2) < -(2*m^2*b) := by
  have hA : 1 ≤ a := by linarith
  have h₀ : 1 ≤ a^4 := one_le_pow₀ hA
  have h₁ : a ≤ a^4 := by simpa using pow_le_pow_right₀ hA (show 1 ≤ 4 by omega)
  have h₂ : 128*a^4 ≤ a^11 := calc
    _ ≤ a*a^4 := by gcongr
    _ = a^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ hA (by omega)
  have h₃ : 6 + 2*a^4 + 8*N*b + 2*b < b*a^11/4 := by
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ b by linarith)
    have h₅ := mul_le_mul_of_nonneg_right (hN.trans h₁) (show 0 ≤ b by linarith)
    have h₆ : a^4 ≤ b*a^4 := le_mul_of_one_le_left (by positivity) hb
    have h₇ : b ≤ b*a^4 := le_mul_of_one_le_right (by linarith) h₀
    linarith only [h₀,h₄,h₅,h₆,h₇]
  have h₄ := mul_lt_mul_of_pos_left h₃ (show 0 < m^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right hq (show 0 ≤ m*b*a^11 by positivity)
  linarith only [h₄,h₅]

end
end ZilberPink.Precision.DiskObstruction
