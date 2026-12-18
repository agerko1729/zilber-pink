import Mathlib.NumberTheory.Height.NumberField

/-!
# An integral denominator bounded by the number field height

At a finite place the factor in the scalar height is a power of
the ideal norm. That integer belongs to the corresponding ideal
power, so it clears the denominator at that place. The product
over the finite support is a common denominator.
-/

namespace ZilberPink.ProjectiveHeight

open NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

private theorem local_denominator (w : FinitePlace K) (x : K) :
    ∃ a : ℕ, (a : ℝ) = max (w x) 1 ∧ w.maximalIdeal.valuation K ((a : K) * x) ≤ 1 := by
  let v := w.maximalIdeal
  have he := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hreal : w x = WithZeroMulInt.toNNReal he.ne_zero (v.valuation K x) :=
    (w.norm_embedding_eq x).symm.trans (FinitePlace.norm_embedding' v x)
  have hiff : w x ≤ 1 ↔ v.valuation K x ≤ 1 := by
    rw [hreal, NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff he]
  by_cases hv : v.valuation K x ≤ 1
  · exact ⟨1, by simp [max_eq_right (hiff.mpr hv)], by simpa using hv⟩
  have hpos : 1 < v.valuation K x := lt_of_not_ge hv
  have hne := (zero_lt_one.trans hpos).ne'
  let n := (WithZero.log (v.valuation K x)).toNat
  have hn : v.valuation K x = WithZero.exp (n : ℤ) := by
    have hl : 0 ≤ WithZero.log (v.valuation K x) :=
      (WithZero.le_log_iff_exp_le hne).mpr hpos.le
    simp [n, Int.toNat_of_nonneg hl, WithZero.exp_log hne]
  let a := Ideal.absNorm (v.asIdeal ^ n)
  refine ⟨a, ?_, ?_⟩
  · rw [max_eq_left (le_of_not_ge (mt hiff.mp hv)), hreal, hn,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    simp [a, WithZero.exp]
  · have ha : v.intValuation (a : 𝓞 K) ≤ WithZero.exp (-(n : ℤ)) :=
      (v.intValuation_le_pow_iff_mem _ n).mpr (Ideal.absNorm_mem _)
    have ha' : v.valuation K (a : K) ≤ WithZero.exp (-(n : ℤ)) := by
      rw [← map_natCast (algebraMap (𝓞 K) K) a, v.valuation_of_algebraMap]
      exact ha
    change v.valuation K ((a : K) * x) ≤ 1
    rw [map_mul, hn]
    calc
      _ ≤ WithZero.exp (-(n : ℤ)) * WithZero.exp (n : ℤ) := mul_le_mul_left ha' _
      _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

/-- The finite-place part of the height is itself a positive integer
clearing the denominator. -/
theorem exists_finprod_denominator (x : K) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) = (∏ᶠ w : FinitePlace K, max (w x) 1) ∧
      IsIntegral ℤ ((N : K) * x) := by
  classical
  by_cases hx : x = 0
  · subst x
    exact ⟨1, zero_lt_one, by simp, by simp only [mul_zero, isIntegral_zero]⟩
  choose a he ha using fun w : FinitePlace K => local_denominator w x
  have hpos (w : FinitePlace K) : 0 < a w := by
    have h : (0 : ℝ) < a w := by rw [he]; exact zero_lt_one.trans_le (le_max_right _ _)
    exact_mod_cast h
  let S := (FinitePlace.hasFiniteMulSupport hx).toFinset
  have hS (w : FinitePlace K) (hw : w ∉ S) : w x = 1 := by
    by_contra h
    exact hw ((FinitePlace.hasFiniteMulSupport hx).mem_toFinset.mpr h)
  let N := ∏ w ∈ S, a w
  have hd (w : FinitePlace K) : a w ∣ N := by
    by_cases hw : w ∈ S
    · exact Finset.dvd_prod_of_mem _ hw
    · have h : a w = 1 := by
        have hh := he w
        rw [hS w hw, max_self] at hh
        exact_mod_cast hh
      simp [h]
  refine ⟨N, Finset.prod_pos fun w _ => hpos w, ?_, ?_⟩
  · have hh : Function.mulSupport (fun w : FinitePlace K => max (w x) 1) ⊆ S := by
      intro w hw
      by_contra hn
      exact hw (by simp [hS w hn])
    rw [finprod_eq_prod_of_mulSupport_subset _ hh]
    simp only [N, Nat.cast_prod, he]
  · have hall (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
        v.valuation K ((N : K) * x) ≤ 1 := by
      let w := FinitePlace.mk v
      obtain ⟨m, hm⟩ := hd w
      have hv : v.valuation K ((a w : K) * x) ≤ 1 := by
        simpa only [w, FinitePlace.maximalIdeal_mk] using ha w
      have hv' : v.valuation K (m : K) ≤ 1 := by
        simpa only [map_natCast] using v.valuation_le_one (K := K) (m : 𝓞 K)
      rw [hm, Nat.cast_mul, mul_comm (a w : K), mul_assoc, map_mul]
      exact mul_le_one₀ hv' zero_le' hv
    obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hall
    rw [← hy]
    exact RingOfIntegers.isIntegral_coe y

/-- For the unnormalized multiplicative height over a number field,
a positive denominator can be chosen at most as large as the height. -/
theorem exists_denominator (x : K) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Height.mulHeight₁ x ∧ IsIntegral ℤ ((N : K) * x) := by
  obtain ⟨N, hN, he, hi⟩ := exists_finprod_denominator x
  refine ⟨N, hN, ?_, hi⟩
  rw [NumberField.mulHeight₁_eq, ← he]
  have h : 1 ≤ ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult :=
    Finset.one_le_prod fun w _ => one_le_pow₀ (le_max_right _ _)
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) h

end ZilberPink.ProjectiveHeight
