import ZilberPink.GaugeGenericEquivalence
import ZilberPink.GaugeLineDescent

/-!
# Arithmetic descent from one independent comparison
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

variable {n : ℕ} {e : Option (Fin r) → ℕ} {x : Coeffs r n → ℂ} {σ : ArithmeticAut}

def IndependentAt (P : Finset ℂ) (A : Data r) (σ : ArithmeticAut) :=
  ∃ (e : Option (Fin r) → ℕ) (n : ℕ) (x : Coeffs r n → ℂ),
    (∀ i z, z ∉ P → A i z = family P e x i z) ∧ GaugeDescent.Generic x σ

theorem RationalInParameter.exists_independent (h : RationalInParameter P A) : ∃ σ, IndependentAt P A σ := by
  obtain ⟨e,n,x,hx⟩ := exists_family P A h
  obtain ⟨σ,hσ⟩ := GaugeDescent.exists_generic x
  exact ⟨σ,e,n,x,hx,hσ⟩

variable (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
include hp

theorem invariant_of_generic (h : GaugeDescent.Generic x σ) (k : Compare P a e x (σ ∘ x))
    (τ : ArithmeticAut) : Compare P a e x (τ ∘ x) := by
  apply h.invariant (R := Compare P a e) ⟨fun _ => Iso.refl _,Iso.symm,Iso.trans⟩ _ k τ
  intro ρ u v huv
  unfold Compare at huv ⊢
  simpa only [act_family hp] using huv.acted hp ρ

/-- The independent automorphism depends only on the coefficients,
not on the equivalence relation or a hypothesized descent. -/
theorem arithmetic_iff_one (h : RationalInParameter P A) (hs : IndependentAt P A σ) :
    ArithmeticModel P a A ↔ Iso P a A (act A σ) := by
  refine ⟨fun ha => ha.invariant hp σ,fun hi => (arithmeticModel_iff_invariant hp h).mpr fun τ => ?_⟩
  obtain ⟨e,n,x,hx,hh⟩ := hs
  have k : Iso P a A (family P e x) := Iso.congr hx
  have hk : Compare P a e x (σ ∘ x) := by
    unfold Compare
    rw [← act_family hp]
    exact (k.symm.trans hi).trans (k.acted hp σ)
  have ht := invariant_of_generic hp hh hk τ
  rw [Compare,← act_family hp] at ht
  exact (k.trans ht).trans (k.acted hp τ).symm

end FilteredLine
end
end ZilberPink.Fuchsian
