import ZilberPink.OUCalculus
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Conjugate rational differential equations

Each component of the field may have its own denominator.
The initial values are conjugate and all denominators are
nonzero there. The parameter itself may be included among
the coordinates, with derivative one.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter MvPolynomial
open scoped Topology

variable {I : Type*} {σ : ℂ ≃+* ℂ} {x y : ℂ → I → ℂ}

theorem RationalPair.polynomial (σ : ℂ ≃+* ℂ) (x y : ℂ → I → ℂ) (p : MvPolynomial I ℂ) :
    RationalPair σ x y (fun z => eval (x z) p) (fun z => eval (y z) (p.map σ.toRingHom)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using RationalPair.const (σ := σ) (x := x) (y := y) a
  | add p q ih ih' => simpa only [map_add] using ih.add ih'
  | mul_X p i ih => simpa using ih.mul (RationalPair.coord i)

theorem RationalPair.ratio (h₀ : ∀ i, σ (x 0 i) = y 0 i) (p q : MvPolynomial I ℂ)
    (hq : eval (x 0) q ≠ 0) :
    RationalPair σ x y (fun z => eval (x z) p / eval (x z) q)
      (fun z => eval (y z) (p.map σ.toRingHom) / eval (y z) (q.map σ.toRingHom)) := by
  have hd := RationalPair.polynomial σ x y q
  have hn : eval (y 0) (q.map σ.toRingHom) ≠ 0 := by
    rw [← hd.start h₀]
    exact (map_ne_zero σ).mpr hq
  simpa only [div_eq_mul_inv] using (RationalPair.polynomial σ x y p).mul (hd.inv hq hn)

structure SolvesRational (x : ℂ → I → ℂ) (P Q : I → MvPolynomial I ℂ) : Prop where
  analytic : ∀ i, AnalyticAt ℂ (fun z => x z i) 0
  regular : ∀ i, eval (x 0) (Q i) ≠ 0
  equation : ∀ i, deriv (fun z => x z i) =ᶠ[𝓝 0] (fun z => eval (x z) (P i) / eval (x z) (Q i))

theorem SolvesRational.conjugateODE {P Q : I → MvPolynomial I ℂ}
    (hx : SolvesRational x P Q)
    (hy : SolvesRational y (fun i => (P i).map σ.toRingHom) (fun i => (Q i).map σ.toRingHom))
    (h₀ : ∀ i, σ (x 0 i) = y 0 i) : ConjugateODE σ x y :=
  ⟨hx.analytic, hy.analytic, h₀, fun i =>
    (RationalPair.ratio h₀ (P i) (Q i) (hx.regular i)).congr (hx.equation i).symm (hy.equation i).symm⟩

theorem ConjugateODE.iterated_ratio (H : ConjugateODE σ x y) (p q : MvPolynomial I ℂ)
    (hq : eval (x 0) q ≠ 0) (n : ℕ) :
    σ (iteratedDeriv n (fun z => eval (x z) p / eval (x z) q) 0) =
      iteratedDeriv n (fun z => eval (y z) (p.map σ.toRingHom) / eval (y z) (q.map σ.toRingHom)) 0 :=
  (RationalPair.ratio H.start p q hq).iterated H n

end ZilberPink.OrbitDescent.Jet
