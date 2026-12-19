import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Differentiation along a polynomial trajectory

The differential equation is needed only as a germ. The
observed affine coordinates can be a projection of the
trajectory in a larger affine space.
-/

namespace ZilberPink.Separation

open Filter MvPolynomial
open scoped Topology

abbrev PolyField (n : ℕ) := Fin n → MvPolynomial (Fin n) ℂ

variable {n : ℕ} {A : PolyField n} {γ : ℂ → Fin n → ℂ}

def Follows (γ : ℂ → Fin n → ℂ) (A : PolyField n) : Prop :=
  AnalyticAt ℂ γ 0 ∧ ∀ᶠ z in 𝓝 0, ∀ i, deriv (fun t => γ t i) z = eval (γ z) (A i)

noncomputable def lieDerivative (A : PolyField n) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ i, A i * pderiv i p

noncomputable def lieIter (A : PolyField n) (p : MvPolynomial (Fin n) ℂ) : ℕ → MvPolynomial (Fin n) ℂ
  | 0 => p
  | k+1 => lieDerivative A (lieIter A p k)

private theorem deriv_eval (p : MvPolynomial (Fin n) ℂ) {z : ℂ}
    (ha : AnalyticAt ℂ γ z) :
    deriv (fun t => eval (γ t) p) z =
      ∑ i, eval (γ z) (pderiv i p) * deriv (fun t => γ t i) z := by
  have hp (p : MvPolynomial (Fin n) ℂ) : DifferentiableAt ℂ (fun t => eval (γ t) p) z :=
    (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp ha) p).differentiableAt
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ih hj =>
    simp only [map_add,add_mul,Finset.sum_add_distrib,deriv_fun_add (hp p) (hp q),ih,hj]
  | mul_X p j ih =>
    have hd := (analyticAt_pi_iff.mp ha j).differentiableAt
    simp only [pderiv_mul,map_add,map_mul,eval_X,add_mul,Finset.sum_add_distrib,deriv_fun_mul (hp p) hd,ih]
    have he : (∑ i, eval (γ z) p * eval (γ z) (pderiv i (X j)) *
        deriv (fun t => γ t i) z) = eval (γ z) p * deriv (fun t => γ t j) z := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        rw [pderiv_X_of_ne hij.symm,map_zero,mul_zero,zero_mul]
      · simp
    rw [he, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem Follows.iterated (h : Follows γ A) (p : MvPolynomial (Fin n) ℂ) (v : ℕ) :
    iteratedDeriv v (fun t => eval (γ t) p) =ᶠ[𝓝 0] (fun t => eval (γ t) (lieIter A p v)) := by
  induction v with
  | zero => simp [lieIter]
  | succ v ih =>
    rw [iteratedDeriv_succ]
    filter_upwards [ih.deriv,h.1.eventually_analyticAt,h.2] with z hz ha hf
    rw [hz,deriv_eval _ ha,lieIter,lieDerivative,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul,hf i,mul_comm]

theorem Follows.iterated_projection {d : ℕ} (h : Follows γ A) (e : Fin d → Fin n)
    (p : MvPolynomial (Fin d) ℂ) (v : ℕ) :
    iteratedDeriv v (fun t => eval (γ t ∘ e) p) 0 = eval (γ 0) (lieIter A (rename e p) v) := by
  simpa only [eval_rename] using (h.iterated (rename e p) v).self_of_nhds

end ZilberPink.Separation
