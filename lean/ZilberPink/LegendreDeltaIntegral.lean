import ZilberPink.LegendreDeltaRational
import ZilberPink.CMIntegral

/-!
# Integrality at an imaginary-quadratic Legendre period
-/

namespace ZilberPink.Legendre

noncomputable section

variable {x : ℂ}

theorem exceptional_integral_j (hx : x ∈ exceptional) : IsIntegral ℤ (jInvariant x) := by
  have he := Patch.covers hx.1 hx.2.1
  rw [← Delta.J_patch (Patch.pick x) he]
  have hi : IsIntegral ℤ (768:ℂ) := by
    simpa using (isIntegral_algebraMap (A := ℂ) (x := (768:ℤ)))
  exact (Delta.integral_J ((Patch.pick x).positive_value he) hx.2.2).add hi

theorem exceptional_integral_scaled (hx : x ∈ exceptional) : IsIntegral ℤ (16*x) :=
  integral_scaled_of_j hx.1 hx.2.1 (exceptional_integral_j hx)

theorem exceptional_integral_reciprocal (hx : x ∈ exceptional) : IsIntegral ℤ (16/x) :=
  integral_reciprocal_of_j hx.1 hx.2.1 (exceptional_integral_j hx)

theorem exceptional_integral_complement (hx : x ∈ exceptional) : IsIntegral ℤ (16/(1-x)) :=
  integral_complement_of_j hx.1 hx.2.1 (exceptional_integral_j hx)

theorem rational_exceptional_iff (q : ℚ) :
    (q:ℂ) ∈ exceptional ↔ q = -1 ∨ q = 1/2 ∨ q = 2 := by
  constructor
  · intro h
    exact rational_of_integral_j (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)
      (exceptional_integral_j h)
  rintro (rfl | rfl | rfl)
  · simpa using neg_one_exceptional
  · simpa using half_exceptional
  simpa using two_exceptional

end
end ZilberPink.Legendre
