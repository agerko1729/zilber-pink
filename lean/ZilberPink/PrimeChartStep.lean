import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Basic
import ZilberPink.PolynomialSpecialization
import ZilberPink.PrimeChartLocus

/-!
# Eliminating one coordinate of an affine prime locus

Use the quotient domain as a generic point. Its copy of the
complex constants allows evaluations at ordinary points to be
compared with the quotient map. Away from a leading coefficient,
one equation suffices in the dependent case.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial

variable {n : ℕ}

/-- The first coordinate is free over the projected locus, or a
single equation suffices off the zero set of its leading coefficient.
Its formal derivative lies outside the prime. -/
theorem step (P : Spec (n + 1)) :
    (∀ (z : ℂ) (x : Vec n), x ∈ locus (tail P) → Fin.cons z x ∈ locus P) ∨
    ∃ f : Polynomial (MvPolynomial (Fin n) ℂ),
      (finSuccEquiv ℂ n).symm f ∈ P.asIdeal ∧ f.leadingCoeff ∉ (tail P).asIdeal ∧
      (finSuccEquiv ℂ n).symm f.derivative ∉ P.asIdeal ∧
      ∀ (z : ℂ) (x : Vec n), x ∈ locus (tail P) → eval x f.leadingCoeff ≠ 0 →
        f.eval₂ (eval x) z = 0 → Fin.cons z x ∈ locus P := by
  let A := MvPolynomial (Fin (n + 1)) ℂ ⧸ P.asIdeal
  let ι := algebraMap ℂ A
  haveI : CharZero A := charZero_of_injective_algebraMap ι.injective
  let e := finSuccEquiv ℂ n
  let q := (Ideal.Quotient.mk P.asIdeal).comp e.symm.toRingHom
  let g := q.comp Polynomial.C
  let u := q Polynomial.X
  have he (p : Polynomial (MvPolynomial (Fin n) ℂ)) :
      p.eval₂ g u = 0 ↔ e.symm p ∈ P.asIdeal := by
    change p.eval₂ (q.comp Polynomial.C) (q Polynomial.X) = 0 ↔ _
    rw [← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]
    exact Ideal.Quotient.eq_zero_iff_mem
  have ht (a : MvPolynomial (Fin n) ℂ) : g a = 0 ↔ a ∈ (tail P).asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem
  have hk (x : Vec n) (hx : x ∈ locus (tail P)) : RingHom.ker g ≤ RingHom.ker (ι.comp (eval x)) := by
    intro a ha
    change ι (eval x a) = 0
    rw [hx a ((ht a).mp ha), map_zero]
  have lift (z : ℂ) (x : Vec n) (hl : ∀ p : Polynomial (MvPolynomial (Fin n) ℂ),
      p.eval₂ g u = 0 → p.eval₂ (ι.comp (eval x)) (ι z) = 0) : Fin.cons z x ∈ locus P := by
    intro p hp
    have h := hl (e p) ((he _).mpr (by rwa [e.symm_apply_apply]))
    rw [← Polynomial.hom_eval₂, map_eq_zero] at h
    rw [← e.symm_apply_apply p, eval_cons]
    exact h
  rcases Specialization.one_step_unramified g u with h | ⟨f, hf, hc, hd, h⟩
  · exact Or.inl fun z x hx => lift z x (h _ (hk x hx) (ι z))
  refine Or.inr ⟨f, (he _).mp hf, (ht _).not.mp hc, (he _).not.mp hd, ?_⟩
  intro z x hx hl hr
  apply lift z x
  apply h _ (hk x hx) (ι z)
  · exact (map_ne_zero ι).mpr hl
  · rw [← Polynomial.hom_eval₂, hr, map_zero]

end ZilberPink.PrimeChart
