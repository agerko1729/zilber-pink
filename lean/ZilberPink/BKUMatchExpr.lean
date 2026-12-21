import ZilberPink.HeckeExcessJets
import ZilberPink.ArithmeticRetractHorizontal

/-!
# Rational differential expressions on a punctured line
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r : ℕ} {P Q : Finset ℂ} {A B : ℂ → Mat r}

open Legendre.HeckeExcess

variable {U I J : Type} {v : U → ℂ → I → ℂ} {f : U → ℂ → ℂ}

theorem expr_sum (s : Finset J) {g : J → U → ℂ → ℂ} (h : ∀ j, Expr v (g j)) :
    Expr v (fun u t => ∑ j ∈ s, g j u t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Expr.scalar (v:=v) 0
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

theorem expr_matrix_mul {n m : ℕ} {F : U → ℂ → Retract.Rect n r} {G : U → ℂ → Retract.Rect r m}
    (hF : ∀ i j, Expr v (fun u t => F u t i j)) (hG : ∀ i j, Expr v (fun u t => G u t i j)) (i : Fin n) (j : Fin m) :
    Expr v (fun u t => (F u t * G u t) i j) := by
  simp only [Matrix.mul_apply]
  exact expr_sum Finset.univ (fun k => (hF i k).mul (hG k j))

theorem expr_eval (hf : Expr v f) (p : Polynomial ℂ) : Expr v (fun u t => p.eval (f u t)) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh => simpa only [Polynomial.eval_add] using ih.add jh
  | monomial n a => simpa only [Polynomial.eval_monomial] using (Expr.scalar a).mul (hf.pow n)

theorem expr_poles (hf : Expr v f) (P : Finset ℂ) : Expr v (fun u t => poles P (f u t)) := by
  classical
  unfold poles
  induction P using Finset.induction with
  | empty => simpa using Expr.scalar (v:=v) 1
  | insert j s hj ih => simpa only [Finset.prod_insert hj] using (hf.sub (Expr.scalar j)).mul ih

theorem expr_regular (hA : Regular P A) (hf : Expr v f) (ha : ∀ u, ContinuousAt (f u) 0)
    (hm : ∀ u, f u 0 ∉ P) (i j : Fin r) : Expr v (fun u t => A (f u t) i j) := by
  obtain ⟨N,p,hp⟩ := hA
  have ht := ((expr_poles hf P).pow N).inv (fun u => pow_ne_zero _ ((poles_ne_zero ..).mpr (hm u)))
  refine ((expr_eval hf (p i j)).mul ht).congr fun u => ?_
  filter_upwards [(ha u).eventually (P.finite_toSet.isClosed.isOpen_compl.mem_nhds (hm u))] with t ht
  rw [hp _ ht,div_eq_mul_inv]

end
end ZilberPink.CurveMatch
