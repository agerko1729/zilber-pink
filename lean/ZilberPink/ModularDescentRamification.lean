import ZilberPink.ModularDescentDerivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits

/-!
# Two ramification orders force arithmetic descent

Coefficients of the difference are algebraic. Above a
transcendental input the two polynomials have disjoint
zeros of multiplicity at least three and two respectively.
Common algebraic roots are counted using the gcd.
-/

namespace ZilberPink.ArithmeticDerivation

open Polynomial
noncomputable section

variable {p q : Polynomial ℂ}

private theorem proportional (h : p ∣ q) (hp : p ≠ 0) (hq : q ≠ 0) (hd : q.natDegree ≤ p.natDegree) :
    ∃ c, q = p * C c := by
  obtain ⟨b,rfl⟩ := h
  rw [natDegree_mul hp (right_ne_zero_of_mul hq)] at hd
  exact ⟨b.coeff 0,congrArg (p * ·) (eq_C_of_natDegree_eq_zero (by omega))⟩

theorem algebraic_of_ramification (hp : p ≠ 0) (hq : q ≠ 0) (hn : ¬ ∃ c, q = p * C c)
    (ha : ∀ n, IsAlgebraic ℚ ((p-q).coeff n))
    (hr : ∀ z, ¬ IsAlgebraic ℚ z →
      (p.eval z = 0 → 3 ≤ p.rootMultiplicity z ∧ q.eval z ≠ 0) ∧ (q.eval z = 0 → 2 ≤ q.rootMultiplicity z)) :
    ∀ n, IsAlgebraic ℚ (p.coeff n) := by
  classical
  have hh (δ : ArithmeticDerivation) : polynomial δ p = 0 := by
    let r := polynomial δ p
    have he : r = polynomial δ q := by
      apply sub_eq_zero.mp
      rw [show r = polynomial δ p from rfl,← map_sub]
      ext n
      rw [polynomial_coeff,δ.kills (ha n),coeff_zero]
    by_contra h
    have h₀ : r ≠ 0 := h
    let g := gcd p q
    have h₁ : g ∣ p := gcd_dvd_left _ _
    have h₂ : g ∣ q := gcd_dvd_right _ _
    have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero hp h₁
    have hroot (z : ℂ) :
        4*p.rootMultiplicity z + 3*q.rootMultiplicity z ≤ 6*r.rootMultiplicity z + g.rootMultiplicity z := by
      by_cases hz : IsAlgebraic ℚ z
      · have ht := (le_rootMultiplicity_iff h₀).mpr (δ.polynomial_fixed_root (p := p) hz)
        have hu := (le_rootMultiplicity_iff h₀).mpr (he.symm ▸ δ.polynomial_fixed_root (p := q) hz)
        have hv : min (p.rootMultiplicity z) (q.rootMultiplicity z) ≤ g.rootMultiplicity z := by
          apply (le_rootMultiplicity_iff hg).mpr
          exact dvd_gcd ((le_rootMultiplicity_iff hp).mp (min_le_left _ _))
            ((le_rootMultiplicity_iff hq).mp (min_le_right _ _))
        omega
      by_cases hzp : p.eval z = 0
      · obtain ⟨ht,hu⟩ := (hr z hz).1 hzp
        have hv := (le_rootMultiplicity_iff h₀).mpr (δ.polynomial_root (p := p) z)
        rw [rootMultiplicity_eq_zero (p := q) hu]
        omega
      rw [rootMultiplicity_eq_zero (p := p) hzp]
      by_cases hzq : q.eval z = 0
      · have ht := (hr z hz).2 hzq
        have hu := (le_rootMultiplicity_iff h₀).mpr (he.symm ▸ δ.polynomial_root (p := q) z)
        omega
      rw [rootMultiplicity_eq_zero (p := q) hzq]
      omega
    have hc : 4 • p.roots + 3 • q.roots ≤ 6 • r.roots + g.roots := by
      rw [Multiset.le_iff_count]
      intro x
      simpa only [Multiset.count_add,Multiset.count_nsmul,Polynomial.count_roots] using hroot x
    have hd := Multiset.card_le_card hc
    simp only [Multiset.card_add,Multiset.card_nsmul,← (IsAlgClosed.splits _).natDegree_eq_card_roots] at hd
    have hp' : r.natDegree ≤ p.natDegree := δ.polynomial_degree p
    have hq' : r.natDegree ≤ q.natDegree := he ▸ δ.polynomial_degree q
    have hg₁ := natDegree_le_of_dvd h₁ hp
    have hg₂ := natDegree_le_of_dvd h₂ hq
    have hu : p ∣ g := (associated_of_dvd_of_natDegree_le h₁ hp (by omega)).symm.dvd
    exact hn (proportional (hu.trans h₂) hp hq (by omega))
  exact fun n => detects fun δ => by rw [← polynomial_coeff,hh,coeff_zero]

end
end ZilberPink.ArithmeticDerivation
