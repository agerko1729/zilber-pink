import ZilberPink.LegendreDeltaRational
import ZilberPink.LegendreDeltaLines

/-!
# Arithmetic obstructions on affine graphs in the Legendre square

An integral slope forces the scaled translation to be integral.
For graphs through the origin both the scaled slope and its scaled
reciprocal must be integral. These are necessary conditions for
both j-invariants at one point to be integral.
-/

namespace ZilberPink.Legendre.PeriodSquare.AffineGraph

noncomputable section

/-- Two elementary obstructions, one for translations and one for dilations. -/
def Obstruction (a b : ℂ) : Prop :=
  (IsIntegral ℤ a ∧ ¬ IsIntegral ℤ (16*b)) ∨
    (b = 0 ∧ (¬ IsIntegral ℤ (256*a) ∨ ¬ IsIntegral ℤ (256/a)))

theorem Obstruction.not_joint_integral {a b x y : ℂ} (h : Obstruction a b)
    (h₀ : x ≠ 0) (h₁ : x ≠ 1) (h₂ : y ≠ 0) (h₃ : y ≠ 1) (he : y = a*x+b)
    (hx : IsIntegral ℤ (jInvariant x)) (hy : IsIntegral ℤ (jInvariant y)) : False := by
  have hp := integral_scaled_of_j h₀ h₁ hx
  have hq := integral_scaled_of_j h₂ h₃ hy
  rcases h with ⟨ha,hb⟩ | ⟨rfl,h⟩
  · rw [show 16*b = 16*y - a*(16*x) by rw [he]; ring] at hb
    exact hb (hq.sub (ha.mul hp))
  rw [add_zero] at he
  have ha : a ≠ 0 := by rintro rfl; simp [he] at h₂
  rcases h with h | h
  · rw [show 256*a = (16*y)*(16/x) by rw [he]; field_simp; ring] at h
    exact h (hq.mul (integral_reciprocal_of_j h₀ h₁ hx))
  rw [show 256/a = (16*x)*(16/y) by rw [he]; field_simp; ring] at h
  exact h (hp.mul (integral_reciprocal_of_j h₂ h₃ hy))

theorem Obstruction.distinct_branches {a b : ℂ} (h : Obstruction a b) :
    ¬ (a = 1 ∧ b = 0 ∨ a = -1 ∧ b = 1) := by
  intro he
  have he' : (1/2:ℂ) = a*(1/2)+b := by rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  have ht : IsIntegral ℤ (jInvariant (1/2)) := by
    rw [show jInvariant (1/2) = 1728 by norm_num [jInvariant]]
    simpa using (isIntegral_algebraMap (A := ℂ) (x := (1728:ℤ)))
  exact h.not_joint_integral (by norm_num) (by norm_num) (by norm_num) (by norm_num) he' ht ht

theorem obstruction_shift {b : ℚ} (hb : ¬ ∃ n : ℤ, 16*b = n) : Obstruction 1 b := by
  refine .inl ⟨isIntegral_one,fun h => hb (rat_integer_of_integral ?_)⟩
  push_cast
  exact h

theorem obstruction_scale {a : ℚ} (ha : ¬ ∃ n : ℤ, 256/a = n) : Obstruction a 0 := by
  refine .inr ⟨rfl,.inr (fun h => ha (rat_integer_of_integral ?_))⟩
  push_cast
  exact h

theorem obstruction_third : Obstruction 1 (1/3) := by
  have h : ¬ ∃ n : ℤ, 16*(1/3:ℚ) = n := by
    rintro ⟨n,hn⟩
    have ht : (16:ℤ) = 3*n := by exact_mod_cast (show (16:ℚ) = 3*(n:ℚ) by linarith)
    omega
  simpa using obstruction_shift h

theorem obstruction_three : Obstruction 3 0 := by
  have h : ¬ ∃ n : ℤ, (256:ℚ)/3 = n := by
    rintro ⟨n,hn⟩
    have ht : (256:ℤ) = 3*n := by exact_mod_cast (show (256:ℚ) = 3*(n:ℚ) by linarith)
    omega
  simpa using obstruction_scale h

end
end ZilberPink.Legendre.PeriodSquare.AffineGraph
