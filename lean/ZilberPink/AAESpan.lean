import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Complex.Basic

/-!
# Bounded columns for a univariate ideal

Multipliers of degree at most the input bound suffice to
represent every element of the ideal of degree at most
that bound. Reduce the multipliers modulo a nonzero input.
-/

namespace ZilberPink.Precision.Univariate

open Polynomial
noncomputable section

variable {I : Type} (B : ℕ) (p : I → Polynomial ℂ)

def column (j : I × Fin (B+1)) := X^j.2.val * p j.1

def space := Submodule.span ℂ (Set.range (column B p))

theorem mul_mem {a : Polynomial ℂ} (ha : a.natDegree ≤ B) (i : I) : a * p i ∈ space B p := by
  rw [a.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le ha),Finset.sum_mul]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [mul_assoc,← smul_eq_C_mul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨(i,⟨k,Finset.mem_range.mp hk⟩),rfl⟩

theorem input_mem (i : I) : p i ∈ space B p := by
  simpa using mul_mem B p (a := 1) (by simp) i

theorem mem_ideal {a : Polynomial ℂ} (ha : a ∈ space B p) : a ∈ Ideal.span (Set.range p) := by
  let H := Ideal.span (Set.range p)
  have hh : space B p ≤ H.restrictScalars ℂ := Submodule.span_le.mpr (by
    rintro _ ⟨⟨i,k⟩,rfl⟩
    exact H.mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩))
  exact hh ha

variable [Fintype I] (hd : ∀ i, (p i).natDegree ≤ B)
include hd

theorem ideal_mem {j : I} (hj : p j ≠ 0) {a : Polynomial ℂ} (ha : a.natDegree ≤ B)
    (hm : a ∈ Ideal.span (Set.range p)) : a ∈ space B p := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial ℂ)).mp hm
  let r := fun i => c i % p j
  let b := ∑ i, r i * p i
  let t := ∑ i, (c i / p j) * p i
  have he : b + p j * t = a := by
    rw [← hc]
    simp only [b,t,r,Finset.mul_sum,← Finset.sum_add_distrib,smul_eq_mul,← mul_assoc,← add_mul,
      EuclideanDomain.mod_add_div]
  have hr (i) : (r i).natDegree ≤ (p j).natDegree := by
    by_cases hn : r i = 0
    · simp [hn]
    exact (natDegree_lt_natDegree hn (degree_mod_lt _ hj)).le
  have hb : b.natDegree ≤ (p j).natDegree + B :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ => natDegree_mul_le.trans (Nat.add_le_add (hr i) (hd i)))
  have ht : t.natDegree ≤ B := by
    by_cases hn : t = 0
    · simp [hn]
    have h : (p j * t).natDegree ≤ (p j).natDegree + B := by
      rw [show p j * t = a - b by rw [← he,add_sub_cancel_left]]
      exact (natDegree_sub_le _ _).trans (max_le (ha.trans (Nat.le_add_left ..)) hb)
    rw [natDegree_mul hj hn] at h
    omega
  rw [← he,mul_comm (p j)]
  exact (space B p).add_mem ((space B p).sum_mem fun i _ => mul_mem B p ((hr i).trans (hd j)) i)
    (mul_mem B p ht j)

theorem dvd_of_minimal {a : Polynomial ℂ} (ha : a ∈ space B p) (hn : a ≠ 0)
    (hmin : ∀ b ∈ space B p, b ≠ 0 → a.natDegree ≤ b.natDegree) (j : I) : a ∣ p j := by
  by_cases hz : p j = 0
  · simp [hz]
  apply EuclideanDomain.mod_eq_zero.mp
  by_contra h
  have ht := natDegree_lt_natDegree h (degree_mod_lt (p j) hn)
  have hd' := (hmin _ (input_mem B p j) hz).trans (hd j)
  have hi : p j % a ∈ Ideal.span (Set.range p) := by
    rw [show p j % a = p j - a * (p j / a) from eq_sub_iff_add_eq.mpr (EuclideanDomain.mod_add_div ..)]
    exact (Ideal.span _).sub_mem (Ideal.subset_span ⟨j,rfl⟩) ((Ideal.span _).mul_mem_right _ (mem_ideal B p ha))
  exact ht.not_ge (hmin _ (ideal_mem B p hd hz (ht.le.trans hd') hi) h)

end
end ZilberPink.Precision.Univariate
