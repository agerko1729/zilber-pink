import ZilberPink.OURational
import ZilberPink.OGTransport

/-!
# Horizontal jets along conjugate rational differential equations

For two given analytic lifts, regular expressions in the
coordinates give connection matrices and filtered basis
columns. Conjugacy of their Taylor coefficients follows
by differentiation of the rational expressions, avoiding
any continuity assumption on the field automorphism.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter
open scoped Topology

variable {I : Type*} {r h : ℕ}

def RationalEntries (σ : ArithmeticAut) (x y : ℂ → I → ℂ) (A B : Frame r h) : Prop :=
  ∀ i j, RationalPair σ.toRingEquiv x y (fun z => A z i j) (fun z => B z i j)

variable {σ : ArithmeticAut} {x y : ℂ → I → ℂ}
    {A B : Frame r h} {T U C D : Frame r r}

theorem RationalEntries.of_ratios (h₀ : ∀ i, σ (x 0 i) = y 0 i)
    (he : ∀ i j, ∃ p q : MvPolynomial I ℂ, MvPolynomial.eval (x 0) q ≠ 0 ∧
      (∀ᶠ z in 𝓝 0, A z i j = MvPolynomial.eval (x z) p / MvPolynomial.eval (x z) q) ∧
      (∀ᶠ z in 𝓝 0, B z i j = MvPolynomial.eval (y z) (p.map σ.toRingEquiv.toRingHom) /
        MvPolynomial.eval (y z) (q.map σ.toRingEquiv.toRingHom))) :
    RationalEntries σ x y A B := by
  intro i j
  obtain ⟨p,q,hq,hA,hB⟩ := he i j
  exact (RationalPair.ratio (σ := σ.toRingEquiv) h₀ p q hq).congr
    (hA.mono fun _ h => h.symm) (hB.mono fun _ h => h.symm)

theorem RationalEntries.analytic (h : RationalEntries σ x y A B) (H : ConjugateODE σ.toRingEquiv x y) :
    AnalyticEntries A ∧ AnalyticEntries B :=
  ⟨fun i j => ((h i j).analytic H).1, fun i j => ((h i j).analytic H).2⟩

theorem RationalEntries.derivatives (h : RationalEntries σ x y A B)
    (H : ConjugateODE σ.toRingEquiv x y) : ConjugateDerivatives σ A B :=
  fun n i j => (h i j).iterated H n

theorem ConjugateODE.horizontal (H : ConjugateODE σ.toRingEquiv x y)
    (ht : Transport T C) (hu : Transport U D)
    (hc : RationalEntries σ x y C D) (hf : RationalEntries σ x y A B) :
    ConjugateDerivatives σ (fun z => T z * A z) (fun z => U z * B z) :=
  conjugate_horizontal ht hu (hf.analytic H).1 (hf.analytic H).2 (hc.derivatives H) (hf.derivatives H)

end ZilberPink.OrbitDescent.Jet
