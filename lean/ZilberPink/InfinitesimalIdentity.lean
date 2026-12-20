import ZilberPink.InfinitesimalBound

/-!
# Clearing the denominators in the linearized comparison equation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open PlaneFlag
variable {P : Finset ℂ} {d : Fin r → ℤ} {N M Q R : PolMat r} {t : ℂ}

def Clears (P : Finset ℂ) (k : ℕ) (Q : PolMat r) (F : ℂ → Mat r) :=
  ∀ z ∉ P, evaluate Q z = poles P z ^ k • F z

def overPoles (P : Finset ℂ) (k : ℕ) (Q : PolMat r) (z : ℂ) :=
  (poles P z ^ k)⁻¹ • evaluate Q z

theorem clears_overPoles (P : Finset ℂ) (k : ℕ) (Q : PolMat r) :
    Clears P k Q (overPoles P k Q) := by
  intro z hz
  rw [overPoles,smul_smul,mul_inv_cancel₀ (pow_ne_zero k ((poles_ne_zero P z).mpr hz)),one_smul]

theorem Clears.eq {k : ℕ} (h : Clears P k Q F) (ht : t ∉ P) : F t = overPoles P k Q t := by
  apply (smul_right_inj (pow_ne_zero k ((poles_ne_zero P t).mpr ht))).mp
  exact (h t ht).symm.trans (clears_overPoles P k Q t ht)

theorem Clears.differentiable {k : ℕ} (h : Clears P k Q F) (ht : t ∉ P) : DifferentiableAt ℂ F t := by
  have he : F =ᶠ[𝓝 t] overPoles P k Q := (P.finite_toSet.isClosed.isOpen_compl.eventually_mem ht).mono fun _ hu => h.eq hu
  have hd : DifferentiableAt ℂ (poles P) t := by
    rw [← funext (eval_polePolynomial P)]
    exact ((polePolynomial P).hasDerivAt t).differentiableAt
  exact (((hd.pow k).inv (pow_ne_zero k ((poles_ne_zero P t).mpr ht))).smul
    (hasDerivAt_evaluate Q t).differentiableAt).congr_of_eventuallyEq he

theorem Clears.first (h : Clears P 1 Q F) (ht : t ∉ P) :
    evaluate (derivative Q) t =
      poles P t • deriv F t + (polePolynomial P).derivative.eval t • F t := by
  have he : evaluate Q =ᶠ[𝓝 t] fun z => (polePolynomial P).eval z • F z := by
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.eventually_mem ht] with z hz
    rw [h z hz,pow_one,eval_polePolynomial]
  have hd := (((polePolynomial P).hasDerivAt t).fun_smul (h.differentiable ht).hasDerivAt).congr_of_eventuallyEq he
  simpa only [eval_polePolynomial] using (hasDerivAt_evaluate Q t).unique hd

def operator (P : Finset ℂ) (N Q : PolMat r) : PolMat r :=
  polePolynomial P • derivative Q - (polePolynomial P).derivative • Q - (N * Q - Q * N)

theorem operator_eval (ha : Clears P 1 N A) (hq : Clears P 1 Q F) (ht : t ∉ P) :
    evaluate (operator P N Q) t = poles P t ^ 2 • (deriv F t - (A t * F t - F t * A t)) := by
  simp only [operator,evaluate_sub,evaluate_smul,evaluate_mul,eval_polePolynomial,hq.first ht,ha t ht,
    hq t ht,pow_one,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_smul,pow_two]
  rw [mul_comm (poles P t) ((polePolynomial P).derivative.eval t)]
  abel

theorem equation_iff (ha : Clears P 1 N A) (hb : Clears P 2 M B) (hq : Clears P 1 Q F) :
    Solution P A B F ↔ operator P N Q = M := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    apply Polynomial.eq_of_infinite_eval_eq
    apply P.finite_toSet.infinite_compl.mono
    intro z hz
    change evaluate (operator P N Q) z i j = evaluate M z i j
    have hd : deriv F z = A z * F z - F z * A z + B z := (h z hz).deriv
    rw [operator_eval ha hq hz,hb z hz,hd,add_sub_cancel_left]
  intro h z hz
  have he := operator_eval ha hq hz
  rw [h,hb z hz] at he
  have hk := (smul_right_inj (pow_ne_zero 2 ((poles_ne_zero P z).mpr hz))).mp he.symm
  exact (hq.differentiable hz).hasDerivAt.congr_deriv (sub_eq_iff_eq_add'.mp hk)

end Infinitesimal
end
end ZilberPink.Fuchsian
