import ZilberPink.Base

/-!
# Monic polynomials in a distinguished variable
-/

namespace ZilberPink.Coordinates.Weierstrass

variable {m : ℕ}

/-- Polynomial with coefficients in degrees strictly below `m`. -/
noncomputable def lower (c : Vec m) (z : ℂ) : ℂ :=
  ∑ i : Fin m, c i * z ^ (i : ℕ)

/-- The monic degree-`m` polynomial with lower coefficients `c`. -/
noncomputable def monic (c : Vec m) (z : ℂ) : ℂ := lower c z + z ^ m

@[simp] theorem lower_zero (z : ℂ) : lower (0 : Vec m) z = 0 := by simp [lower]

@[simp] theorem monic_zero (z : ℂ) : monic (0 : Vec m) z = z ^ m := by simp [monic]

theorem lower_succ (c : Vec (m + 1)) (z : ℂ) :
    lower c z = c 0 + z * lower (Fin.tail c) z := by
  unfold lower
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Fin.tail]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

end ZilberPink.Coordinates.Weierstrass
