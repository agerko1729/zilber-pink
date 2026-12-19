import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Powers of numerator and denominator ideals

A generator of a principal power of the ideal
has prescribed absolute value at every finite
place, including after extension.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open NumberField
open scoped NumberField nonZeroDivisors

theorem exists_generator {K : Type} [Field K] [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    ∃ (m : ℕ) (c : 𝓞 K), 0 < m ∧ I^m = Ideal.span {c} := by
  let J : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  let m := orderOf (ClassGroup.mk0 J)
  have h : ClassGroup.mk0 (J^m) = 1 := by rw [map_pow]; exact pow_orderOf_eq_one _
  have hp := (ClassGroup.mk0_eq_one_iff (J^m).property).mp h
  obtain ⟨c,hc⟩ := (Submodule.isPrincipal_iff _).mp hp
  exact ⟨m,c,orderOf_pos _,hc⟩

variable {R : Type*} [CommRing R] (v : R → ℝ)
    (hm : ∀ x y, v (x*y) = v x * v y)
    (ha : ∀ x y, v (x+y) ≤ max (v x) (v y)) (hb : ∀ x, 0 ≤ v x ∧ v x ≤ 1)

include hm ha hb

private theorem value_pair {x y z : R} (h : z ∈ Ideal.span {x,y}) : v z ≤ max (v x) (v y) := by
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp h
  rw [← he]
  refine (ha _ _).trans (max_le_max ?_ ?_) <;> rw [hm]
  · exact mul_le_of_le_one_left (hb _).1 (hb _).2
  · exact mul_le_of_le_one_left (hb _).1 (hb _).2

private theorem value_power (x y : R) (m : ℕ) {z : R} (h : z ∈ (Ideal.span {x,y})^m) :
    v z ≤ (max (v x) (v y))^m := by
  induction m generalizing z with
  | zero => rw [pow_zero]; exact (hb _).2
  | succ m ih =>
    rw [pow_succ] at h ⊢
    refine Submodule.mul_induction_on h ?_ ?_
    · intro t ht w hw
      rw [hm]
      exact mul_le_mul (ih ht) (value_pair v hm ha hb hw) (hb _).1
        (pow_nonneg ((hb x).1.trans (le_max_left _ _)) _)
    · exact fun t w ht hw => (ha _ _).trans (max_le ht hw)

theorem value_generator {x y c : R} {m : ℕ} (hp : ∀ x, v (x^m) = (v x)^m)
    (hc : (Ideal.span {x,y})^m = Ideal.span {c}) : v c = (max (v x) (v y))^m := by
  have h (t : R) (ht : t ∈ Ideal.span {x,y}) : (v t)^m ≤ v c := by
    have he := Ideal.pow_mem_pow ht m
    rw [hc,Ideal.mem_span_singleton] at he
    obtain ⟨u,hu⟩ := he
    rw [← hp,hu,hm]
    exact mul_le_of_le_one_right (hb _).1 (hb _).2
  apply le_antisymm
  · apply value_power v hm ha hb
    rw [hc]
    exact Ideal.subset_span (by simp)
  rcases le_total (v x) (v y) with he|he
  · rw [max_eq_right he]; exact h _ (Ideal.subset_span (by simp))
  · rw [max_eq_left he]; exact h _ (Ideal.subset_span (by simp))

end
end ZilberPink.Precision.LineApprox
