import ZilberPink.OJSpace
import ZilberPink.PluckerAction

/-!
# A matrix of rational polynomials on alternating tensors

With rational nodes the tensor power of the inverse
interpolation matrix has a common scalar denominator.
We clear it by taking the adjugate before specialization.
-/

namespace ZilberPink.OrbitDescent.Jet

open Matrix

noncomputable section

variable {l r : ℕ}

def copyMatrix {R : Type} [Zero R] (r : ℕ) (A : Matrix (Fin l) (Fin l) R) :
    Matrix (Index l r) (Index l r) R :=
  fun p q => if p.2 = q.2 then A p.1 q.1 else 0

theorem copyMatrix_mulVec (A : Matrix (Fin l) (Fin l) ℂ) (v : Space l r) :
    (copyMatrix r A).mulVec v = mix A v := by
  ext p
  change (∑ q, copyMatrix r A p q * v q) = ∑ i, A p.1 i * v (i,p.2)
  rw [Fintype.sum_prod_type]
  simp [copyMatrix, ite_mul]

def rationalNodes (a : Fin l → ℚ) : Fin l → ℂ := fun i => a i

theorem rationalNodes_injective {a : Fin l → ℚ} (ha : Function.Injective a) :
    Function.Injective (rationalNodes a) := fun _ _ h => ha (Rat.cast_injective h)

def polynomialNodes (a : Fin l → ℚ) : Matrix (Fin l) (Fin l) (Polynomial ℚ) :=
  vandermonde (fun i => Polynomial.C (a i) * Polynomial.X)

def evaluate (u : ℂ) : Polynomial ℚ →+* ℂ := Polynomial.eval₂RingHom (algebraMap ℚ ℂ) u

theorem evaluate_nodes (a : Fin l → ℚ) (u : ℂ) :
    (evaluate u).mapMatrix (polynomialNodes a) = nodes (rationalNodes a) u := by
  ext i j
  change evaluate u ((Polynomial.C (a i) * Polynomial.X)^j.val) = ((a i : ℂ) * u)^j.val
  simp [evaluate]

def clearedOperator (a : Fin l → ℚ) (r k : ℕ) :
    Matrix (Fin k → Index l r) (Fin k → Index l r) (Polynomial ℚ) :=
  fun p q => ∏ j, copyMatrix r (polynomialNodes a).adjugate (p j) (q j)

theorem evaluate_clearedOperator {a : Fin l → ℚ} (ha : Function.Injective a) (r k : ℕ)
    {u : ℂ} (hu : u ≠ 0) :
    (clearedOperator a r k).map (evaluate u) =
      (nodes (rationalNodes a) u).det^k • Plucker.power k (copyMatrix r (nodes (rationalNodes a) u)⁻¹) := by
  let T := nodes (rationalNodes a) u
  have hd : T.det ≠ 0 := (det_nodes (rationalNodes_injective ha) hu).ne_zero
  have he : (evaluate u).mapMatrix (polynomialNodes a).adjugate = T.det • T⁻¹ := by
    rw [RingHom.map_adjugate, evaluate_nodes, Matrix.inv_def, Ring.inverse_eq_inv, smul_smul,
      mul_inv_cancel₀ hd, one_smul]
  have h (p q : Index l r) : evaluate u (copyMatrix r (polynomialNodes a).adjugate p q) =
      T.det * copyMatrix r T⁻¹ p q := by
    unfold copyMatrix
    by_cases h : p.2 = q.2
    · rw [if_pos h, if_pos h]
      exact congrFun (congrFun he p.1) q.1
    · rw [if_neg h, if_neg h, map_zero, mul_zero]
  ext p q
  change evaluate u (∏ j, copyMatrix r (polynomialNodes a).adjugate (p j) (q j)) =
    T.det^k * ∏ j, copyMatrix r T⁻¹ (p j) (q j)
  simp only [map_prod, h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

end
end ZilberPink.OrbitDescent.Jet
