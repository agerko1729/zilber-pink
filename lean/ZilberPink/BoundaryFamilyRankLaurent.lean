import ZilberPink.BoundaryFamilyPolynomial
import ZilberPink.BoundaryFamilyCyclic
import ZilberPink.InfinitesimalNormal

/-! Clearing the Laurent powers of the filtration at infinity by
one scalar power preserves every step. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates PlaneFlag LogDegree ArithmeticKernel
open scoped Topology
noncomputable section

variable {n h r : ℕ} {v : Vec h} {C : Specialization.Chart v n} {u : Vec n → ℂ}
  {B : Vec n → PolMat r}

theorem Poly.shift (hu : RegularOverAlgebraics C.g u) : Poly C (fun y => Polynomial.C (u y) + Polynomial.X) := by
  refine ⟨fun k => ?_,1,fun y => ?_⟩
  · have hX : Poly C (fun _ => Polynomial.X) := by
      simpa using Poly.monomial (regular_rat (C:=C) 1) 1
    simpa only [Polynomial.coeff_add] using ((Poly.constant hu).coeff k).add (hX.coeff k)
  exact (Polynomial.natDegree_add_le _ _).trans (by simp)

def shiftPoly (B : PolMat r) (v : ℂ) : PolMat r := fun i j => (B i j).comp (Polynomial.C v + Polynomial.X)

theorem eval_shiftPoly (B : PolMat r) (v z : ℂ) : evaluate (shiftPoly B v) z = evaluate B (v+z) := by
  ext i j
  change ((B i j).comp (Polynomial.C v + Polynomial.X)).eval z = (B i j).eval (v+z)
  simp

theorem PolyFrame.shift (hB : PolyFrame C B) (hu : RegularOverAlgebraics C.g u) :
    PolyFrame C (fun y => shiftPoly (B y) (u y)) := fun i j => (hB i j).comp (Poly.shift hu)

theorem PolyFrame.eval (hB : PolyFrame C B) (hu : RegularOverAlgebraics C.g u) :
    ArithmeticKernel.Regular C (fun y => evaluate (B y) (u y)) := by
  simpa only [eval_shiftPoly,add_zero] using (hB.shift hu).regular

theorem PolyFrame.at_infinity (hB : PolyFrame C B) (d : Fin r → ℤ) :
    ∃ (D : Vec n → PolMat r) (m : ℤ), PolyFrame C D ∧ ∀ y (z:ℂ), z ≠ 0 →
      evaluate (D y) z = z^m • (scale d z * evaluate (B y) z⁻¹) := by
  choose k hk using fun i j => (hB i j).bound
  obtain ⟨m,hm⟩ := (Set.finite_range (fun ij : Fin r × Fin r => (k ij.1 ij.2:ℤ)-d ij.1)).bddAbove
  let D : Vec n → PolMat r := fun y i j => ∑ l ∈ Finset.range (k i j+1),
    Polynomial.monomial (m+d i-l).toNat ((B y i j).coeff l)
  refine ⟨D,m,fun i j => Poly.sum _ fun l => Poly.monomial ((hB i j).coeff l) _,fun y z hz => ?_⟩
  ext i j
  rw [Matrix.smul_apply,scale,diagonal_mul,smul_eq_mul]
  change (D y i j).eval z = z^m * (z^d i * (B y i j).eval z⁻¹)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hk i j y)),Finset.mul_sum,Finset.mul_sum]
  simp only [D,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hi := hm (mem_range_self (i,j))
  change (k i j:ℤ) - d i ≤ m at hi
  have hl := Finset.mem_range.mp hl
  rw [←zpow_natCast z,Int.toNat_of_nonneg (by omega),zpow_sub₀ hz,zpow_add₀ hz,zpow_natCast,inv_pow]
  ring

end
end ZilberPink.Fuchsian.BoundaryFamily
