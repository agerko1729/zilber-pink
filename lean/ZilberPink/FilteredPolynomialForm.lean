import ZilberPink.FilteredPolynomialSystem

/-!
# Removing the poles in the horizontal equation for the polarization
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

namespace Filtered

variable {N Q B : PolMat r} {t : ℂ} {a : Fin r → ℤ} {w : ℤ}

theorem first (h : Clears P e Q F) (ht : t ∉ P) :
    evaluate (Q.map Polynomial.derivative) t =
      poles P t ^ e • deriv F t + (polePolynomial P ^ e).derivative.eval t • F t := by
  have he : evaluate Q =ᶠ[𝓝 t] fun z => (polePolynomial P ^ e).eval z • F z := by
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.eventually_mem ht] with z hz
    rw [h z hz,Polynomial.eval_pow,eval_polePolynomial]
  have hd := (((polePolynomial P ^ e).hasDerivAt t).fun_smul (h.differentiable ht).hasDerivAt).congr_of_eventuallyEq he
  simpa only [Polynomial.eval_pow,eval_polePolynomial] using (hasDerivAt_evaluate Q t).unique hd

theorem eval_form (ha : Clears P 1 N A) (hq : Clears P e Q F) (ht : t ∉ P) :
    evaluate (formOp (polePolynomial P) (polePolynomial P ^ e) N Q) t =
      (poles P t * (poles P t ^ e)^2) • (deriv F t - (FlatForm.dual A t * F t - F t * A t)) := by
  simp only [formOp,eval_add,evaluate_sub,evaluate_smul,evaluate_mul,eval_transpose,
    Polynomial.eval_mul,Polynomial.eval_pow,eval_polePolynomial,first hq ht,ha t ht,hq t ht,pow_one,transpose_smul,
    smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_smul,FlatForm.dual,neg_mul,smul_neg]
  module

theorem form_iff (ha : Clears P 1 N A) (hq : Clears P e Q F) :
    Horizontal P A (FlatForm.dual A) F ↔ formOp (polePolynomial P) (polePolynomial P ^ e) N Q = 0 := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    apply coefficient_zero (P := P)
    intro t ht
    have hd : deriv F t = FlatForm.dual A t * F t - F t * A t := (h t ht).deriv
    rw [eval_form ha hq ht,hd,sub_self,smul_zero]
    rfl
  intro he t ht
  have hx : poles P t ≠ 0 := (poles_ne_zero _ _).mpr ht
  have hk := eval_form ha hq ht
  rw [he] at hk
  have hz : evaluate (0 : PolMat r) t = 0 := map_zero (Polynomial.evalRingHom t).mapMatrix
  rw [hz] at hk
  have hy := (smul_eq_zero.mp hk.symm).resolve_left (mul_ne_zero hx (pow_ne_zero 2 (pow_ne_zero e hx)))
  exact (hq.differentiable ht).hasDerivAt.congr_deriv (sub_eq_zero.mp hy)

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
