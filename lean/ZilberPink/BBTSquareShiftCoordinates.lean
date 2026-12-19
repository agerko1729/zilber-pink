import ZilberPink.BBTSquareShiftCount

/-!
# Explicit quadratic coordinates over the shifted singular values
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates AffineLine Set
noncomputable section

theorem diagonal_coordinates (x : Space triple) :
    x ∈ fiber 1 ↔ (2*coord x - 1)^2 = 5 ∨ (2*coord x - 3)^2 = 5 := by
  let y := coord x
  have he : (y-1)^4 - (2+1)*(y-1)^2 + 1 = ((2*y-1)^2-5)*((2*y-3)^2-5)/16 := by ring
  change (y-1)^4 - (2+1)*(y-1)^2 + 1 = 0 ↔ _
  rw [he,div_eq_zero_iff,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  simp only [show (16:ℂ) ≠ 0 by norm_num,or_false]
  rfl

theorem offDiagonal_coordinates (x : Space triple) :
    x ∈ fiber 4 ∨ x ∈ fiber (1/2) ↔ (coord x)^2 = 2 ∨ (coord x-2)^2 = 2 ∨
      (coord x - 1)^2 = 2 ∨ (coord x - 1)^2 = 1/2 := by
  let y := coord x
  have h₁ : (y-1)^4 - (2+4)*(y-1)^2 + 1 = (y^2-2)*((y-2)^2-2) := by ring
  have h₂ : (y-1)^4 - (2+1/2)*(y-1)^2 + 1 = ((y-1)^2-2)*((y-1)^2-1/2) := by ring
  change (y-1)^4 - (2+4)*(y-1)^2 + 1 = 0 ∨ (y-1)^4 - (2+1/2)*(y-1)^2 + 1 = 0 ↔ _
  simp only [h₁,h₂,mul_eq_zero,sub_eq_zero,or_assoc,y]

private theorem algebraic_of_square {y : ℂ} {a : ℚ} (he : y^2 = (a:ℂ)) : IsAlgebraic ℚ y := by
  refine ⟨Polynomial.X^2 - Polynomial.C a,?_,?_⟩
  · exact (Polynomial.monic_X_pow_sub_C _ (by decide)).ne_zero
  simp [he]

theorem algebraic_of_singular {x : Space triple} (hx : values x ∈ nodes) : IsAlgebraic ℚ (coord x) := by
  have h₂ : IsAlgebraic ℚ (2:ℂ) := by simpa using (isAlgebraic_algebraMap (A := ℂ) (2:ℚ))
  have h₃ : IsAlgebraic ℚ (3:ℂ) := by simpa using (isAlgebraic_algebraMap (A := ℂ) (3:ℚ))
  have hi : IsAlgebraic ℚ ((2:ℂ)⁻¹) := by simpa using (isAlgebraic_algebraMap (A := ℂ) ((2:ℚ)⁻¹))
  rcases (values_node_iff _).mp hx with h | h
  · rcases (diagonal_coordinates _).mp h with h | h
    · have he := algebraic_of_square (a := 5) (by exact_mod_cast h)
      simpa using hi.mul (he.add (isAlgebraic_one (R := ℚ) (A := ℂ)))
    have he := algebraic_of_square (a := 5) (by exact_mod_cast h)
    simpa using hi.mul (he.add h₃)
  rcases (offDiagonal_coordinates _).mp h with h | h | h | h
  · exact algebraic_of_square (a := 2) (by exact_mod_cast h)
  · have he := algebraic_of_square (a := 2) (by exact_mod_cast h)
    simpa using he.add h₂
  · have he := algebraic_of_square (a := 2) (by exact_mod_cast h)
    simpa using he.add (isAlgebraic_one (R := ℚ) (A := ℂ))
  have he := algebraic_of_square (a := 1/2) (by simpa using h)
  simpa using he.add (isAlgebraic_one (R := ℚ) (A := ℂ))

end
end ZilberPink.Legendre.ShiftPlane
