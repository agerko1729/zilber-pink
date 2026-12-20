import ZilberPink.InfinitesimalBaseChange
import ZilberPink.FlatFormFrame

/-!
# Polynomial equations for a horizontal form and transverse isotropic filtration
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

def formOp (D E : Polynomial K) (N Q : PM r K) :=
  D • (E • Q.map Polynomial.derivative - E.derivative • Q) + E • (N.transpose * Q + Q * N)

def dropOp (D : Polynomial K) (N B : PM r K) :=
  B.adjugate * (D • B.map Polynomial.derivative - N * B)

def pairOp (Q B : PM r K) := B.transpose * Q * B

theorem coefficient_zero {B : PolMat r} {i j : Fin r} (h : ∀ t ∉ P, evaluate B t i j = 0) :
    B i j = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply P.finite_toSet.infinite_compl.mono
  intro t ht
  change (B i j).eval t = Polynomial.eval t 0
  rw [Polynomial.eval_zero]
  exact h t ht

theorem eval_of_zero {i j : Fin r} (h : B i j = 0) (z : ℂ) : evaluate B z i j = 0 := by
  change (B i j).eval z = 0
  rw [h,Polynomial.eval_zero]

theorem eval_transpose (B : PolMat r) (t : ℂ) : evaluate B.transpose t = (evaluate B t).transpose := rfl

theorem eval_adjugate (B : PolMat r) (t : ℂ) : evaluate B.adjugate t = (evaluate B t).adjugate :=
  (Polynomial.evalRingHom t).map_adjugate B

theorem eval_add (B Q : PolMat r) (t : ℂ) : evaluate (B+Q) t = evaluate B t + evaluate Q t :=
  map_add (Polynomial.evalRingHom t).mapMatrix B Q

theorem eval_deriv (B : PolMat r) (t : ℂ) : evaluate (B.map Polynomial.derivative) t = deriv (evaluate B) t :=
  (hasDerivAt_evaluate B t).deriv.symm

theorem eval_drop (ha : Clears P 1 N A) (ht : t ∉ P) (hB : (evaluate B t).det ≠ 0) :
    evaluate (dropOp (polePolynomial P) N B) t = (poles P t * (evaluate B t).det) •
      ((evaluate B t)⁻¹ * (deriv (evaluate B) t - A t * evaluate B t)) := by
  have he : (evaluate B t).det • (evaluate B t)⁻¹ = (evaluate B t).adjugate := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_smul,mul_inv_cancel₀ hB,one_smul]
  simp only [dropOp,evaluate_mul,eval_adjugate,evaluate_sub,evaluate_smul,eval_deriv,eval_polePolynomial,
    ha t ht,pow_one,smul_mul_assoc,← smul_sub,mul_smul_comm,← he,smul_smul]

theorem eval_pair (hq : Clears P e Q F) (ht : t ∉ P) :
    evaluate (pairOp Q B) t = poles P t ^ e • ((evaluate B t).transpose * F t * evaluate B t) := by
  simp only [pairOp,evaluate_mul,eval_transpose,hq t ht,mul_smul_comm,smul_mul_assoc]

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
