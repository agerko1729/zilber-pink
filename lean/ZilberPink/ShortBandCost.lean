import ZilberPink.LevelReturnDyadic

/-!
# Uniform logarithmic depth of the enlarged marking
-/

namespace ZilberPink.ShortBand

open Function Set Module Trace
noncomputable section

def exponent (r d : ℕ) := (((d+1)^(r*r))^2 + 2*r*r)*3^(r*r)

theorem exponent_pos (r d : ℕ) : 0 < exponent r d := by unfold exponent; positivity

theorem core_cost {q i r d : ℕ} (hi : i ≤ 3^(r*r)) (hq : q ≤ (d+1)^(r*r)) (m : ℕ) :
    (2^(m*q^2)*i)^i ≤ 2^((m+1)*exponent r d) := by
  let Q := (d+1)^(r*r)
  have h : i ≤ 2^(2*r*r) := by
    rw [mul_assoc,pow_mul]
    exact hi.trans (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  calc
    _ ≤ (2^(m*Q^2)*2^(2*r*r))^i := by gcongr; decide
    _ = 2^((m*Q^2+2*r*r)*i) := by rw [← pow_add,← pow_mul]
    _ ≤ 2^(((m+1)*(Q^2+2*r*r))*3^(r*r)) := by
      apply Nat.pow_le_pow_right (by decide)
      apply Nat.mul_le_mul _ hi
      rw [mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.le_mul_of_pos_left _ (by omega))
    _ = _ := by rw [mul_assoc]; rfl

theorem cost_le {r d m u : ℕ} {η : ℝ} (hu : 1 ≤ u)
    (h : ((m+1)*exponent r d : ℕ)*Real.log 2 ≤ η*Real.log u) :
    ((2^((m+1)*exponent r d):ℕ):ℝ) ≤ (u:ℝ)^η := by
  have hp : (0:ℝ) < u := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hu)
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),Real.rpow_def_of_pos hp]
  apply Real.exp_le_exp.mpr
  linarith only [h]

end
end ZilberPink.ShortBand
