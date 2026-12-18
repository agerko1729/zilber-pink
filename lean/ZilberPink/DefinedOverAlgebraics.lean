import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import ZilberPink.Chow

/-!
# Equations over the algebraic numbers in fixed coordinates

We use complex forms with algebraic coefficients. They lift along
the inclusion of the relative algebraic closure of the rationals
and are closed under polynomial substitution.
-/

namespace ZilberPink.Chow

variable {P I J : Type}

/-- Finitely many homogeneous forms with algebraic coefficients cut
out the locus inside the ambient set of the given presentation. -/
def DefinedOverAlgebraics (T : Presentation P) (Z : Set P) : Prop :=
  ∃ F : Finset (MvPolynomial (Fin T.n) ℂ),
    (∀ f ∈ F, (∃ d, f.IsHomogeneous d) ∧ ∀ e, IsAlgebraic ℚ (f.coeff e)) ∧
    Z = {x ∈ T.ambient | ∀ f ∈ F, MvPolynomial.eval (T.rep x) f = 0}

theorem exists_algebraic_lift {f : MvPolynomial I ℂ} (h : ∀ e, IsAlgebraic ℚ (f.coeff e)) :
    ∃ g : MvPolynomial I (algebraicClosure ℚ ℂ),
      MvPolynomial.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) g = f := by
  let c (e : I →₀ ℕ) : algebraicClosure ℚ ℂ := ⟨f.coeff e, mem_algebraicClosure_iff.mpr (h e)⟩
  refine ⟨∑ e ∈ f.support, MvPolynomial.monomial e (c e), ?_⟩
  simp only [map_sum, MvPolynomial.map_monomial]
  exact f.as_sum.symm

theorem algebraic_map (g : MvPolynomial I (algebraicClosure ℚ ℂ)) (e : I →₀ ℕ) :
    IsAlgebraic ℚ ((MvPolynomial.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) g).coeff e) := by
  rw [MvPolynomial.coeff_map]
  exact mem_algebraicClosure_iff.mp (g.coeff e).property

theorem algebraic_bind₁ {f : MvPolynomial I ℂ} {g : I → MvPolynomial J ℂ}
    (hf : ∀ e, IsAlgebraic ℚ (f.coeff e)) (hg : ∀ i e, IsAlgebraic ℚ ((g i).coeff e)) :
    ∀ e, IsAlgebraic ℚ ((MvPolynomial.bind₁ g f).coeff e) := by
  obtain ⟨F, hF⟩ := exists_algebraic_lift hf
  choose G hG using fun i => exists_algebraic_lift (hg i)
  simpa only [MvPolynomial.map_bind₁, hF, hG] using algebraic_map (MvPolynomial.bind₁ G F)

end ZilberPink.Chow
