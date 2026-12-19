import ZilberPink.AABFamily
import ZilberPink.TupleSpecialization

/-!
# Algebraic directions preserving the degree of a polynomial
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Coordinates Separation.Nilpotence Set
open scoped Topology

variable {d : ℕ}

private theorem continuous_along (p : Poly d) : ∀ k, Continuous (fun v : Vec d => (along v p).coeff k) := by
  induction p using MvPolynomial.induction_on with
  | C c => intro k; simp only [along,MvPolynomial.aeval_C]; exact continuous_const
  | add p q hp hq =>
    intro k
    simp only [map_add,Polynomial.coeff_add]
    exact (hp k).add (hq k)
  | mul_X p i hp =>
    intro k
    have he (v : Vec d) : along v (p * MvPolynomial.X i) = (along v p * Polynomial.C (v i)) * Polynomial.X := by
      rw [map_mul,show along v (MvPolynomial.X i) = _ from MvPolynomial.aeval_X _ _,mul_assoc]
    cases k with
    | zero => simp only [he,Polynomial.coeff_mul_X_zero]; exact continuous_const
    | succ k =>
      simp only [he,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C]
      exact (hp k).mul (continuous_apply i)

theorem algebraic_direction {p : Poly (d+1)} (hp : p ≠ 0) :
    ∃ v : Vec (d+1), (∀ i, IsAlgebraic ℚ (v i)) ∧ v 0 ≠ 0 ∧ (along v p).coeff p.totalDegree ≠ 0 := by
  obtain ⟨v,hv,hn⟩ := exists_direction hp
  have h := ((continuous_apply 0).continuousAt.eventually_ne hv).and
    ((continuous_along p p.totalDegree).continuousAt.eventually_ne hn)
  obtain ⟨w,hw,ha,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense v) _ h
  exact ⟨w,ha,hw⟩

end ZilberPink.PathCover.PolynomialOpen
