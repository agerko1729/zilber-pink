import ZilberPink.SpinJetRational
import ZilberPink.SpinGlobalDefs
import ZilberPink.EllipticMotionRegular

/-!
# Arithmetic velocities of regular matrix functions
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open PathCover LogDegree PlaneVariation Infinitesimal

variable {r : ℕ} {δ : ArithmeticDerivation} {n : ℕ} {x : ℂ} {P : Finset ℂ} {F : ℂ → Mat r}

theorem deriv_matrix_entry (hf : DifferentiableAt ℂ F x) (i j : Fin r) :
    deriv (fun t => F t i j) x = deriv F x i j :=
  ((LogDegree.entry i j).hasFDerivAt.comp_hasDerivAt _ hf.hasDerivAt).deriv

theorem Drift.regular (h : Regular P F) (hx : x ∉ P) (i j : Fin r) :
    Drift δ n x (fun t => F t i j) (fun t => arithVel δ F t i j) := by
  obtain ⟨m,q,hq⟩ := h
  let p := (polePolynomial P)^m
  have hp (t) : p.eval t = poles P t ^ m := by simp only [p,Polynomial.eval_pow,eval_polePolynomial]
  have hn : p.eval x ≠ 0 := by rw [hp];exact pow_ne_zero _ ((poles_ne_zero _ _).mpr hx)
  have ht (k l : Fin r) : Drift δ n x (fun t => F t k l) (fun t => δ (F t k l) - δ t * deriv (fun u => F u k l) t) := by
    apply Drift.rational (p:=q k l) _ hn
    filter_upwards [(isOpen_punctured P).eventually_mem hx] with t ht
    rw [hp,hq t ht]
  have ha : AnalyticAt ℂ F x := by
    apply frobenius_analytic
    exact analyticAt_pi_iff.mpr fun k => analyticAt_pi_iff.mpr fun l => (ht k l).left
  refine (ht i j).congr .rfl ?_
  filter_upwards [ha.eventually_analyticAt] with t ht
  rw [deriv_matrix_entry ht.differentiableAt]
  rfl

end
end ZilberPink.Fuchsian.SpinSquare
