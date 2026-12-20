import ZilberPink.SchneiderDegrees
import ZilberPink.SchneiderOperator

/-!
# Bounds for the two degrees of the tangency polynomial
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

open Polynomial.Bivariate
variable {P : Bivar} {D : ℕ}

private theorem le_d (p : Bivar) : p.derivative.natDegree ≤ p.natDegree :=
  (natDegree_derivative_le _).trans (Nat.sub_le ..)

theorem degree_partial (p : Bivar) : (partialY p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_partialY,coeff_eq_zero_of_natDegree_lt hi,derivative_zero]

theorem swap_partial (p : Bivar) : swap (partialY p) = (swap p).derivative := by
  ext i j
  rw [swapped_coeff,coeff_partialY,coeff_derivative,coeff_derivative]
  have he : ((i:Polynomial ℂ) + 1) = C ((i:ℂ)+1) := by simp
  rw [he,coeff_mul_C,swapped_coeff]

theorem swap_derivative (p : Bivar) : swap p.derivative = partialY (swap p) := by
  rw [← swap_swap_apply p,← swap_partial,swap_swap_apply,swap_swap_apply]

private theorem degree_combination {U V D₁ D₂ : Bivar} (hu : U.natDegree ≤ D) (hv : V.natDegree ≤ D)
    (hx : D₁.natDegree ≤ 3) (hy : D₂.natDegree ≤ 3) :
    (U^2*D₁ - V^2*D₂).natDegree ≤ 2*D+3 :=
  (natDegree_sub_le ..).trans (max_le (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ hu) hx)
    (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ hv) hy))

theorem degree_tangency {A B : Polynomial ℂ} (ha : A.natDegree ≤ 3) (hb : B.natDegree ≤ 3)
    (hP : size P ≤ D) :
    (tangency A B P).natDegree ≤ 2*D+3 ∧ innerDegree (tangency A B P) ≤ 2*D+3 := by
  have hp : P.natDegree ≤ D := (Nat.le_add_right ..).trans hP
  have hq : (swap P).natDegree ≤ D := (degree_swap _).le.trans ((Nat.le_add_left ..).trans hP)
  constructor
  · exact degree_combination ((le_d P).trans hp) ((degree_partial P).trans hp)
      (natDegree_map_le.trans ha) (by simp)
  rw [← degree_swap,tangency,map_sub,map_mul,map_mul,map_pow,map_pow,swap_partial,swap_derivative,swap_C,swap_map_C]
  exact degree_combination ((degree_partial _).trans hq) ((le_d _).trans hq) (by simp) (natDegree_map_le.trans hb)
end
end ZilberPink.Schneider
