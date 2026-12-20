import ZilberPink.SpinJetRegular
import ZilberPink.CoefficientMotionTest

/-!
# Arithmetic velocities in a polynomial presentation

Applying a field derivation to the tagged coefficients
produces exactly the numerator of the arithmetic velocity
after clearing two powers of the pole polynomial.
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations

open Filter Function Matrix Coordinates PlaneVariation PlaneFlag LogDegree SpinSquare
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable (δ : ArithmeticDerivation) {r l : ℕ} {P : Finset ℂ} {d : Fin r → ℤ} {t : ℂ}

private theorem drift_monomial (a : ℂ) (m : ℕ) :
    Drift δ 1 t (fun z => a * z^m) (fun z => δ a * z^m) := by
  induction m with
  | zero => simpa only [pow_zero,mul_one] using Drift.const (δ:=δ) (n:=1) (x:=t) a
  | succ m ih =>
    simpa only [id_eq,mul_zero,add_zero,pow_succ,mul_assoc] using ih.mul (Drift.ident (δ:=δ) (n:=1) (x:=t))

private theorem drift_coefficients {n : ℕ} (v : Fin n → ℂ) :
    Drift δ 1 t (fun z => (∑ i,Polynomial.monomial i.val (v i)).eval z)
      (fun z => (∑ i,Polynomial.monomial i.val (δ (v i))).eval z) := by
  simpa only [Polynomial.eval_finsetSum,Polynomial.eval_monomial] using
    Drift.sum Finset.univ (fun i _ => drift_monomial (t:=t) δ (v i) i.val)

theorem arithVel_clears (w : Space d l) (hs : scalarPart w = polePolynomial P)
    (hr : Regular P (fun t => system d l (w,t))) :
    Clears P 2 (velocity (scalarPart w) (matrixPart w) (δ ∘ w)) (arithVel δ (fun t => system d l (w,t))) := by
  let A := fun t => system d l (w,t)
  intro z hz
  have hD : Drift δ 1 z (fun t => (scalarPart w).eval t) (fun t => (scalarPart (δ ∘ w)).eval t) :=
    drift_coefficients δ (w ∘ Sum.inl)
  have he : evaluate (matrixPart (δ ∘ w)) z =
      (scalarPart (δ ∘ w)).eval z • A z + poles P z • arithVel δ A z := by
    apply Matrix.ext
    intro i j
    have hN : Drift δ 1 z (fun t => evaluate (matrixPart w) t i j)
        (fun t => evaluate (matrixPart (δ ∘ w)) t i j) :=
      drift_coefficients δ (fun k => w (.inr (.inl ⟨i,j,k⟩)))
    have hh := hD.mul (Drift.regular (n:=1) (δ:=δ) hr hz i j)
    have hh' : (fun t => (scalarPart w).eval t * A t i j) =ᶠ[𝓝 z] fun t => evaluate (matrixPart w) t i j := by
      filter_upwards [P.finite_toSet.isClosed.isOpen_compl.eventually_mem hz] with t ht
      rw [central_clears w hs t ht,hs,eval_polePolynomial,pow_one]
      rfl
    have hu := (hh.congr hh' .rfl).value
    have he' := add_right_cancel (hN.value.symm.trans hu)
    rw [hs,eval_polePolynomial] at he'
    exact he'
  rw [velocity,evaluate_sub,evaluate_smul,evaluate_smul,he,central_clears w hs z hz,
    hs,eval_polePolynomial,pow_one,pow_two,smul_add,smul_smul,smul_smul,smul_smul,
    mul_comm (poles P z) ((scalarPart (δ ∘ w)).eval z)]
  exact add_sub_cancel_left _ _

end
end ZilberPink.Fuchsian.Infinitesimal.Equations
