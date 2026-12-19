import ZilberPink.ParameterBounds

/-!
# Bounding the coefficients of a polynomial determinant by Laplace expansion
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

namespace CoeffBound
variable {L : CoeffField} {N H d : ℕ} {p : Polynomial ℂ}

theorem signed (h : CoeffBound L N H d p) (k : ℕ) : CoeffBound L N H d ((-1)^k*p) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa only [pow_succ',neg_mul,one_mul] using ih.neg

def detCost (n d H : ℕ) := n*(H+(n*d+1)+n)

theorem det {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (h : ∀ i j, CoeffBound L N H d (A i j)) :
    CoeffBound L (N^n) (detCost n d H) (n*d) A.det := by
  induction n with
  | zero =>
    simpa only [Matrix.det_fin_zero,pow_zero,detCost,zero_mul,map_one] using
      (const (d := 0) (z := (1:ℂ)) (Clear.one L))
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    have ht (j : Fin (n+1)) :=
      ((h 0 j).signed j.val).mul (ih (A.submatrix Fin.succ j.succAbove) (fun a b => h _ _))
    have he := sum Finset.univ _ fun j _ => ht j
    rw [Finset.card_fin,← pow_succ'] at he
    apply he.mono _ (by rw [Nat.add_mul,one_mul]; omega)
    have hg : n*(H+(n*d+1)+n) ≤ n*(H+((n+1)*d+1)+(n+1)) := by gcongr <;> omega
    unfold detCost
    simp only [add_mul,one_mul] at *
    omega

end CoeffBound

end Equation
end
end ZilberPink.Energy.Characters
