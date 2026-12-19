import ZilberPink.ParameterDet
import ZilberPink.ParameterNormalized
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Degrees and conjugate bounds for Sylvester matrices
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace CoeffBound
variable {L : CoeffField} {N H d : ℕ} {p q : Poly}

theorem nat (k : ℕ) : CoeffBound L N k d (k : Polynomial ℂ) := by
  simpa only [map_natCast] using (const (d := d) ((Clear.natCast L k).of_dvd (one_dvd N)))

theorem derivative (h : ∀ i, CoeffBound L N H d (p.coeff i)) (i : ℕ) :
    CoeffBound L N (H+p.natDegree+(d+1)) d (p.derivative.coeff i) := by
  rw [coeff_derivative]
  by_cases hi : i+1 ≤ p.natDegree
  · have ht := (h (i+1)).mul ((nat (N := 1) (d := 0) (L := L) (i+1)).mono hi le_rfl)
    simpa only [mul_one,add_zero,Nat.cast_add,Nat.cast_one] using ht
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi),zero_mul]
  exact zero

theorem sylvester (hp : ∀ i, CoeffBound L N H d (p.coeff i))
    (hq : ∀ i, CoeffBound L N H d (q.coeff i)) (m n : ℕ) (i j : Fin (m+n)) :
    CoeffBound L N H d (p.sylvester q m n i j) := by
  induction j using Fin.addCases <;>
    simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right]
  · split <;> first | apply hq | exact zero
  split <;> first | apply hp | exact zero

end CoeffBound

end Equation
end
end ZilberPink.Energy.Characters
