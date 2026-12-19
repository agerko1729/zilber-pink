import ZilberPink.QTScalar

/-!
# Simultaneous degree and denominator estimates for univariate polynomials
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

structure CoeffBound (L : CoeffField) (N H d : ℕ) (p : Polynomial ℂ) : Prop where
  degree : p.natDegree ≤ d
  coeff : ∀ i, Clear L N H (p.coeff i)

namespace CoeffBound

variable {L : CoeffField} {N M H B d e : ℕ} {p q : Polynomial ℂ}

theorem mono (h : CoeffBound L N H d p) (ht : H ≤ B) (hd : d ≤ e) : CoeffBound L N B e p :=
  ⟨h.degree.trans hd,fun i => (h.coeff i).mono ht⟩

theorem zero : CoeffBound L N H d 0 :=
  ⟨by simp,fun i => by simpa using Clear.zero L N H⟩

theorem const {z : ℂ} (h : Clear L N H z) : CoeffBound L N H d (C z) := by
  refine ⟨by simp,fun i => ?_⟩
  by_cases hi : i = 0
  · simpa [hi] using h
  simpa [coeff_C,hi] using Clear.zero L N H

theorem neg (h : CoeffBound L N H d p) : CoeffBound L N H d (-p) := by
  refine ⟨by simpa using h.degree,fun i => ?_⟩
  obtain ⟨v,hv,he,hb⟩ := h.coeff i
  refine ⟨-v,?_,by rw [mul_neg]; exact he.neg,fun σ => by simpa using hb σ⟩
  rw [coeff_neg,← hv]
  rfl

theorem sum {ι : Type} (s : Finset ι) (f : ι → Polynomial ℂ)
    (h : ∀ i ∈ s, CoeffBound L N H d (f i)) :
    CoeffBound L N (H+s.card) d (∑ i ∈ s, f i) := by
  refine ⟨natDegree_sum_le_of_forall_le s f fun i hi => (h i hi).degree,fun j => ?_⟩
  rw [finsetSum_coeff]
  exact Clear.sum s (fun i hi => (h i hi).coeff j)

theorem mul (h : CoeffBound L N H d p) (k : CoeffBound L M B e q) :
    CoeffBound L (N*M) (H+B+(d+e+1)) (d+e) (p*q) := by
  have hd := natDegree_mul_le.trans (Nat.add_le_add h.degree k.degree)
  refine ⟨hd,fun i => ?_⟩
  by_cases hi : i ≤ d+e
  swap
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hi))]
    exact Clear.zero _ _ _
  rw [coeff_mul]
  let s := Finset.antidiagonal i
  refine (Clear.sum s fun a _ => (h.coeff a.1).mul (k.coeff a.2)).mono ?_
  simp only [s,Finset.Nat.card_antidiagonal]
  omega

end CoeffBound
end Equation
end
end ZilberPink.Energy.Characters
