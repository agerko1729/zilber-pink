import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Complex.Basic

/-!
# Total-degree bounds in monic division

The weight of a coefficient includes its power of the distinguished
variable. When a monic divisor has total degree equal to its degree
in that variable, division preserves the total-degree bound.
-/

namespace ZilberPink.Separation.Nilpotence

noncomputable section

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

open Polynomial

variable {n : ℕ}

def Bounded (f : Polynomial (Poly n)) (D : ℕ) : Prop :=
  ∀ i, f.coeff i ≠ 0 → (f.coeff i).totalDegree + i ≤ D

namespace Bounded

variable {f g : Polynomial (Poly n)} {D : ℕ}

lemma coeff_le (hf : Bounded f D) (i : ℕ) : (f.coeff i).totalDegree ≤ D := by
  by_cases h : f.coeff i = 0
  · simp [h]
  · exact (Nat.le_add_right _ _).trans (hf i h)

lemma mono (hf : Bounded f D) {d : ℕ} (h : D ≤ d) : Bounded f d :=
  fun i hi => (hf i hi).trans h

lemma sub (hf : Bounded f D) (hg : Bounded g D) : Bounded (f - g) D := by
  intro i hi
  rw [coeff_sub] at hi ⊢
  by_cases h : f.coeff i = 0
  · simpa [h, MvPolynomial.totalDegree_neg] using hg i (by simpa [h] using hi)
  by_cases h' : g.coeff i = 0
  · simpa [h'] using hf i h
  have hm := MvPolynomial.totalDegree_sub (f.coeff i) (g.coeff i)
  have := hf i h
  have := hg i h'
  omega

lemma C_mul (hf : Bounded f D) (c : Poly n) :
    Bounded (C c * f) (c.totalDegree + D) := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have := hf i (right_ne_zero_of_mul hi)
  have := MvPolynomial.totalDegree_mul c (f.coeff i)
  omega

lemma X_pow_mul (hf : Bounded f D) (j : ℕ) : Bounded (X ^ j * f) (D + j) := by
  intro i hi
  rw [coeff_X_pow_mul'] at hi ⊢
  by_cases h : j ≤ i
  · rw [if_pos h] at hi ⊢
    have := hf (i-j) hi
    omega
  · simp [h] at hi

lemma remainder {f : Polynomial (Poly n)} (hf : Bounded f D)
    (hm : g.Monic) (hg : Bounded g g.natDegree) :
    Bounded (f %ₘ g) D := by
  by_cases h : g.degree ≤ f.degree ∧ f ≠ 0
  · let z := C f.leadingCoeff * X ^ (f.natDegree - g.natDegree)
    have hl : f.leadingCoeff.totalDegree + f.natDegree ≤ D :=
      hf f.natDegree (leadingCoeff_ne_zero.mpr h.2)
    have hd : g.natDegree ≤ f.natDegree := natDegree_le_natDegree h.1
    have hb : Bounded (g * z) D := by
      rw [show g * z = C f.leadingCoeff * (X ^ (f.natDegree - g.natDegree) * g)
        by dsimp [z]; ac_rfl]
      exact ((hg.X_pow_mul _).C_mul _).mono (by omega)
    have he : f %ₘ g = (f - g * z) %ₘ g :=
      modByMonic_eq_of_dvd_sub hm ⟨z, by abel⟩
    rw [he]
    exact remainder (hf.sub hb) hm hg
  · by_cases hz : f = 0
    · simpa [hz] using hf
    · rw [(modByMonic_eq_self_iff hm).mpr (lt_of_not_ge fun hd => h ⟨hd, hz⟩)]
      exact hf
termination_by f.degree
decreasing_by exact div_wf_lemma h hm

end Bounded

end

end ZilberPink.Separation.Nilpotence
