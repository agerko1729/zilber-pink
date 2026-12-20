import ZilberPink.BoundaryFamilyPolynomial
import ZilberPink.BoundaryFamilySpectral

/-! Clearing cyclic powers in arithmetic coordinates. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Filter Set Matrix Coordinates ArithmeticKernel PlaneFlag
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {n h r m : ℕ} {x : Vec h} {C : Specialization.Chart x n}
  {B : Vec n → PolMat r} {N : Vec n → Mat r}

theorem regular_aeval (hN : ArithmeticKernel.Regular C N) (f : Polynomial ℚ) :
    ArithmeticKernel.Regular C (fun y => Polynomial.aeval (N y) f) := by
  have hp (k : ℕ) : ArithmeticKernel.Regular C (fun y => N y ^ k) := by
    induction k with
    | zero => simpa only [pow_zero] using (regular_one (C:=C) (J:=Fin r))
    | succ k ih => simpa only [pow_succ] using ih.mul hN
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add]
    exact fun i j => (hf i j).add (hg i j)
  | monomial k c =>
    simp only [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,rat_matrix,
      map_pow,Polynomial.aeval_X,smul_mul_assoc,one_mul]
    exact fun i j => (regular_rat c).mul (hp k i j)

def shearPoly (K : Fin m → Mat r) (B : PolMat r) : PolMat r :=
  (of fun i j => ∑ k : Fin m, Polynomial.monomial (m-k.val) (K k i j)) *
    (of fun i j => (B i j).comp (Polynomial.X^m))

theorem eval_shear (K : Fin m → Mat r) (B : PolMat r) (z : ℂ) :
    evaluate (shearPoly K B) z = erase K z * evaluate B (z^m) := by
  ext i j
  change (shearPoly K B i j).eval z = ∑ k, erase K z i k * (B k j).eval (z^m)
  simp only [shearPoly,Matrix.mul_apply,Matrix.of_apply,
    Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_monomial,erase,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem PolyFrame.shear {K : Vec n → Fin m → Mat r} (hB : PolyFrame C B)
    (hK : ∀ i, ArithmeticKernel.Regular C (fun y => K y i)) :
    PolyFrame C (fun y => shearPoly (K y) (B y)) := by
  have hX : Poly C (fun _ => Polynomial.X^m) := by
    simpa only [Rat.cast_one,Polynomial.monomial_one_right_eq_X_pow] using
      Poly.monomial (regular_rat (C:=C) 1) m
  apply PolyFrame.mul
  · exact fun i j => Poly.sum Finset.univ fun k => Poly.monomial (hK k i j) _
  exact fun i j => (hB i j).comp hX

end
end ZilberPink.Fuchsian.BoundaryFamily
