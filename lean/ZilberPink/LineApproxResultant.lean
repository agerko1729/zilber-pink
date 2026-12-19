import ZilberPink.RootCollision
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The resultant as a sum of logarithmic distances

We pad the derivative to the degree of the original
polynomial. The resulting determinant contributes
twice the degree times the logarithm of the leading
coefficient. The sum over ordered pairs takes zero
on the diagonal.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

variable {p : Polynomial ℂ} {s : Finset ℂ} (hs : s.val = p.roots)
include hs

theorem card_eq_degree : s.card = p.natDegree := by
  rw [Finset.card,hs,← (IsAlgClosed.splits p).natDegree_eq_card_roots]

theorem eval_prod (t : ℂ) : p.eval t = p.leadingCoeff * ∏ r ∈ s, (t-r) := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots,← hs]
  rfl

theorem derivative_prod {r : ℂ} (hr : r ∈ s) :
    p.derivative.eval r = p.leadingCoeff * ∏ x ∈ s.erase r, (r-x) := by
  classical
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots,← hs]
  rw [derivative_C_mul,eval_mul,eval_C,eval_multiset_prod_X_sub_C_derivative hr]
  rfl

theorem derivative_log {r : ℂ} (hp : p ≠ 0) (hr : r ∈ s) :
    p.derivative.eval r ≠ 0 ∧
      Real.log ‖p.derivative.eval r‖ = Real.log ‖p.leadingCoeff‖ + ∑ x ∈ s, Real.log ‖r-x‖ := by
  classical
  have hl := leadingCoeff_ne_zero.mpr hp
  have h (x : ℂ) (hx : x ∈ s.erase r) : r-x ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hx).symm
  have h' := Finset.prod_ne_zero_iff.mpr h
  rw [derivative_prod hs hr]
  refine ⟨mul_ne_zero hl h',?_⟩
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hl) (norm_ne_zero_iff.mpr h'),norm_prod,
    Real.log_prod (fun x hx => norm_ne_zero_iff.mpr (h x hx))]
  rw [← Finset.sum_erase_add s _ hr,sub_self,norm_zero,Real.log_zero,add_zero]

theorem resultant_log (hp : p ≠ 0) :
    let R := resultant p p.derivative p.natDegree p.natDegree
    R ≠ 0 ∧ Real.log ‖R‖ = 2 * (s.card:ℝ) * Real.log ‖p.leadingCoeff‖ +
      ∑ x ∈ s, ∑ y ∈ s, Real.log ‖x-y‖ := by
  classical
  have hd : p.derivative.natDegree ≤ p.natDegree := (natDegree_derivative_le _).trans (Nat.sub_le _ _)
  have he : resultant p p.derivative p.natDegree p.natDegree =
      p.leadingCoeff ^ s.card * ∏ r ∈ s, p.derivative.eval r := by
    rw [resultant_eq_prod_eval _ _ _ hd (IsAlgClosed.splits _),card_eq_degree hs,← hs]
    rfl
  have hl := pow_ne_zero s.card (leadingCoeff_ne_zero.mpr hp)
  have h' := Finset.prod_ne_zero_iff.mpr fun r hr => (derivative_log hs hp hr).1
  rw [he]
  refine ⟨mul_ne_zero hl h',?_⟩
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hl) (norm_ne_zero_iff.mpr h'),norm_pow,Real.log_pow,
    norm_prod,Real.log_prod (fun r hr => norm_ne_zero_iff.mpr (derivative_log hs hp hr).1),
    Finset.sum_congr rfl (fun r hr => (derivative_log hs hp hr).2),Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul]
  ring

end
end ZilberPink.Precision.LineApprox
