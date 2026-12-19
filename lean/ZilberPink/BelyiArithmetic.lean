import ZilberPink.BelyiProjection
import ZilberPink.BelyiLine
import ZilberPink.AALCurveProjection

/-!
# Arithmetic curve projection from the Belyi polynomial
-/

namespace ZilberPink.Coordinates.AffineLine

open Function Set Polynomial Belyi
noncomputable section

namespace PolynomialCover

variable {P Q : Finset ℂ} (C : PolynomialCover P Q)

private theorem map_lifted (p : Polynomial ℚ) :
    aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) (lifted p) =
      MvPolynomial.map (algebraMap ℚ ℂ) (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [lifted,Polynomial.map_add,map_add] at *
    rw [hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [lifted]

theorem arithmetic (hQ : ∀ z ∈ Q, IsAlgebraic ℚ z) : C.projection.Arithmetic := by
  refine ⟨stable_of_algebraic (fun _ hx => algebraic_of_value C.pass.1 (hQ _ ((C.mem _).mp hx))),hQ,?_⟩
  intro e
  change IsAlgebraic ℚ (C.param.coeff e)
  rw [param,map_lifted,MvPolynomial.coeff_map]
  exact isAlgebraic_algebraMap _

end PolynomialCover

theorem exists_belyi_projection (P : Finset ℂ) (hP : ∀ t ∈ P, IsAlgebraic ℚ t) :
    ∃ Q : Finset ℂ, P ⊆ Q ∧ (∀ t ∈ Q, IsAlgebraic ℚ t) ∧
      ∃ G : (model Q).CurveProjection {0,1}, G.Arithmetic := by
  obtain ⟨Q,hQ,ha,⟨C⟩⟩ := exists_belyi_cover P hP
  refine ⟨Q,hQ,ha,C.projection,C.arithmetic ?_⟩
  intro t ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact isAlgebraic_zero
  · exact isAlgebraic_one

end
end ZilberPink.Coordinates.AffineLine
