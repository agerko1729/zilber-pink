import ZilberPink.TransvectionAffine
import ZilberPink.TransvectionTrace
import ZilberPink.TransvectionSparse
import ZilberPink.AdjointTraceCriterion
import ZilberPink.LegendreDilation

/-!
# Arithmetic moving adjoints for affine elliptic parameters
-/

namespace ZilberPink.Legendre

open Coordinates AffineLine Arithmetic
noncomputable section

namespace Parameter

variable {P : Finset ℂ} {x : Space P} (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ (planePoint x).val) {A B : Parameter (model P)}

theorem Affine.finite_traceOrbit (h : A.Affine) :
    (traceOrbit (galoisAction hP hx) (matrixTrace (A.variation.dyadicPi x))).Finite :=
  finite_traceOrbit_two_of_index hP hx _ (lt_of_lt_of_le (by decide) (h.index x))

theorem Affine.hasAdjoint_pair (hA : A.Affine) (hB : B.Affine)
    (D : (A.variation.directSum B.variation rfl).MonodromySplit (smooth P) x) :
    HasAdjoint hP hx D :=
  hasAdjoint_of_finiteTrace hP hx D
    (A.variation.finite_dyadic_of_directSum B.variation rfl x (hA.finite_traceOrbit hP hx) (hB.finite_traceOrbit hP hx))

end Parameter

namespace Dilation

variable {c : ℂ} (h : c ≠ 0)

theorem left_affine (c : ℂ) : (left c).Affine := Parameter.shifted_affine _ _ _

theorem right_affine : (right h).Affine := by
  refine ⟨c,(1-c)/2,h,fun x => ?_⟩
  change 1/2+c*(coord x-1/2) = _
  ring

theorem algebraic_poles (hc : IsAlgebraic ℚ c) : ∀ t ∈ poles c, IsAlgebraic ℚ t := by
  have hv : IsAlgebraic ℚ (2:ℂ) := by
    rw [← one_add_one_eq_two]
    exact isAlgebraic_one.add isAlgebraic_one
  have ht : IsAlgebraic ℚ (1/2:ℂ) := by rw [one_div]; exact IsAlgebraic.inv_iff.mpr hv
  have hu : IsAlgebraic ℚ ((1/2:ℂ)/c) := by rw [div_eq_mul_inv]; exact ht.mul (IsAlgebraic.inv_iff.mpr hc)
  intro t he
  simp only [poles,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact isAlgebraic_zero
  · exact isAlgebraic_one
  · exact ht.sub hu
  · exact ht.add hu

theorem hasAdjoint (hc : IsAlgebraic ℚ c) {x : Space (poles c)} (hx : IsAlgebraic ℚ (planePoint x).val)
    (D : (system h).MonodromySplit (smooth (poles c)) x) :
    HasAdjoint (algebraic_poles hc) hx D :=
  (left_affine c).hasAdjoint_pair _ hx (right_affine h) D

end Dilation
end
end ZilberPink.Legendre
