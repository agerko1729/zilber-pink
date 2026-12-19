import ZilberPink.CMDominantGap

/-!
# A quadratic difference bound fails at a large principal conjugate
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

variable (v : ℂ) (C : ℝ) (hC : 0 ≤ C) (k : ℕ)
include hC

theorem principal_square_gap :
    ∀ᶠ m : ℕ in atTop, ∀ n ≤ m, ∀ z ∈ Points n, J z ≠ J (CM.principal m) →
      C*((m : ℝ)^k + ‖J (CM.principal m) + v‖ + ‖J z + v‖) < ‖J (CM.principal m) - J z‖^2 := by
  filter_upwards [principal_norm_gap v,principal_large v 1 k,principal_large v (108*C) 2]
    with m hg hk ht
  intro n hn z hz hne
  let X := ‖J (CM.principal m) + v‖
  let Y := ‖J z + v‖
  let Z := ‖J (CM.principal m) - J z‖
  have hM : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hX : 0 < X := lt_of_le_of_lt (by positivity) hk
  have hg' : X ≤ 6*(m:ℝ)*(X-Y) := hg n hn z hz hne
  have hy : Y ≤ X := by
    by_contra! hu
    exact (hX.trans_le hg').not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have hh : X-Y ≤ Z := by
    have h := norm_sub_norm_le (J (CM.principal m)+v) (J z+v)
    rwa [add_sub_add_right_eq_sub] at h
  have h₁ := pow_le_pow_left₀ hX.le (hg'.trans (mul_le_mul_of_nonneg_left hh (by positivity))) 2
  have h₂ : C*((m:ℝ)^k+X+Y) ≤ C*(3*X) := by
    rw [one_mul] at hk
    exact mul_le_mul_of_nonneg_left (by linarith only [hk,hy]) hC
  change C*((m:ℝ)^k+X+Y) < Z^2
  apply h₂.trans_lt
  by_contra! hu
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ (6*(m:ℝ))^2 from sq_nonneg _)
  have h₄ := mul_lt_mul_of_pos_right ht hX
  change 108*C*(m:ℝ)^2*X < X*X at h₄
  nlinarith only [h₁,h₃,h₄]

end Delta
end
end ZilberPink.Legendre
