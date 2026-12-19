import ZilberPink.BelyiModel
import ZilberPink.LegendreDilation

/-!
# The cubic covering of the slope-one-half Legendre base
-/

namespace ZilberPink.Legendre.Dilation

open Coordinates.AffineLine Polynomial Set
noncomputable section

def cubic : Polynomial ℚ := C 3 * X^2 - C 2 * X^3

@[simp] theorem cubic_value (z : ℂ) : Belyi.value cubic z = 3*z^2 - 2*z^3 := by
  simp [Belyi.value,cubic]

theorem cubic_deriv (z : ℂ) : Belyi.value cubic.derivative z = 6*z*(1-z) := by
  simp [Belyi.value,cubic,derivative_pow]
  ring

theorem cubic_degree : cubic.natDegree = 3 := by
  unfold cubic
  compute_degree!

theorem cubic_poles (z : ℂ) :
    z ∈ poles (1/2) ↔ Belyi.value cubic z ∈ ({0,1} : Finset ℂ) := by
  have h₀ : Belyi.value cubic z = z*z*(-2*(z-3/2)) := by rw [cubic_value]; ring
  have h₁ : Belyi.value cubic z - 1 = (z-1)*(z-1)*(-2*(z-(-1/2))) := by rw [cubic_value]; ring
  have hl : lower (1/2) = -1/2 := by norm_num [lower]
  have hu : upper (1/2) = 3/2 := by norm_num [upper]
  simp only [poles,Finset.mem_insert,Finset.mem_singleton,hl,hu]
  rw [← sub_eq_zero (a := Belyi.value cubic z) (b := 1),h₁,h₀]
  simp only [mul_eq_zero,sub_eq_zero,show (-2:ℂ) ≠ 0 by norm_num,false_or,or_self]
  tauto

def cubicCover : PolynomialCover (poles (1/2)) {0,1} where
  poly := cubic
  punctures := Set.ext cubic_poles
  pass := by
    refine ⟨by rw [cubic_degree]; decide,?_⟩
    rintro _ ⟨z,(hz | hz),rfl⟩
    · exact (cubic_poles z).mp hz
    change Belyi.value cubic.derivative z = 0 at hz
    rw [cubic_deriv] at hz
    rcases mul_eq_zero.mp hz with hz | hz
    · exact (cubic_poles z).mp (by rw [(mul_eq_zero.mp hz).resolve_left (by norm_num)]; simp [poles])
    · exact (cubic_poles z).mp (by rw [(sub_eq_zero.mp hz).symm]; simp [poles])

theorem cubic_center (h : (1/2 : ℂ) ≠ 0) : coord (cubicCover.f (center h)) = 1/2 := by
  change Belyi.value cubic (1/2) = 1/2
  norm_num

end
end ZilberPink.Legendre.Dilation
