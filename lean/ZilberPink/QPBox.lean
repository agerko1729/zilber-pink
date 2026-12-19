import ZilberPink.HeightCount
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Modulus bounds for the elementary height boxes

Reversing the integer equation gives an equation of the
same bounded size for the reciprocal of each nonzero root.
-/

namespace ZilberPink.HeightBox

open Polynomial
open scoped NNReal

theorem scalars_inv {k : ℕ} {x : ℂ} (hx : x ∈ scalars k) (hne : x ≠ 0) : x⁻¹ ∈ scalars k := by
  obtain ⟨p,⟨hp,hd,hb⟩,he⟩ := hx
  refine ⟨p.reverse,⟨mt reverse_eq_zero.mp hp,p.reverse_natDegree_le.trans hd,
    fun i => by rw [coeff_reverse]; exact hb _⟩,?_⟩
  letI := invertibleOfNonzero hne
  rw [aeval_def, ← invOf_eq_inv, eval₂_reverse_eq_zero_iff, ← aeval_def]
  exact he

theorem norm_le_of_scalar {k : ℕ} {x : ℂ} (hx : x ∈ scalars k) : ‖x‖ ≤ (2 : ℝ) ^ (k+1) := by
  obtain ⟨p,⟨hp,_,hb⟩,he⟩ := hx
  let q := p.map (algebraMap ℤ ℂ)
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
  have h (i : ℕ) : ‖q.coeff i‖ = ((p.coeff i).natAbs : ℝ) := by
    simp [q, coeff_map]
  have hn : 1 ≤ ‖q.leadingCoeff‖₊ := by
    have hz := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
    rw [← coeff_natDegree, h] at hz
    change (1 : ℝ) ≤ ‖q.leadingCoeff‖
    rw [← coeff_natDegree, h]
    exact_mod_cast (show 1 ≤ (p.coeff q.natDegree).natAbs by exact_mod_cast hz)
  have hle : q.cauchyBound ≤ (2 : ℝ≥0) ^ k + 1 := by
    unfold cauchyBound
    apply add_le_add_left
    refine (div_le_self zero_le hn).trans (Finset.sup_le fun i _ => ?_)
    change ‖q.coeff i‖ ≤ (2 : ℝ) ^ k
    rw [h]
    exact_mod_cast hb i
  have hr : q.IsRoot x := by
    change (p.map (algebraMap ℤ ℂ)).eval x = 0
    rwa [eval_map, ← aeval_def]
  have hh : ‖x‖ ≤ (2 : ℝ) ^ k + 1 := (hr.norm_lt_cauchyBound hq).le.trans hle
  rw [pow_succ]
  linarith only [hh, one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2)]

theorem scalar_lower {k : ℕ} {x : ℂ} (hx : x ∈ scalars k) (hne : x ≠ 0) :
    (2 : ℝ)⁻¹ ^ (k+1) ≤ ‖x‖ := by
  have h := norm_le_of_scalar (scalars_inv hx hne)
  rw [norm_inv] at h
  rw [inv_pow]
  exact (inv_le_comm₀ (by positivity) (norm_pos_iff.mpr hne)).mpr h

theorem integer_mem_scalars {k : ℕ} (hk : 1 ≤ k) {a : ℤ} (ha : a.natAbs ≤ 2 ^ k) :
    (a : ℂ) ∈ scalars k := by
  refine ⟨X - C a, ⟨(monic_X_sub_C a).ne_zero, by rwa [natDegree_X_sub_C], ?_⟩, by simp⟩
  intro i
  by_cases h : i = 0
  · simpa [h] using ha
  rw [coeff_sub, coeff_C, if_neg h, sub_zero, coeff_X]
  split
  · exact one_le_pow₀ (by decide)
  · exact Nat.zero_le _

theorem integer_mem_forms {I : Type} {k : ℕ} (hk : 1 ≤ k) {p : MvPolynomial I ℤ}
    (hd : p.totalDegree ≤ k) (hc : ∀ i, (p.coeff i).natAbs ≤ 2^k) :
    p.map (Int.castRingHom ℂ) ∈ forms I k := by
  classical
  constructor
  · refine le_trans ?_ hd
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  intro i
  rw [MvPolynomial.coeff_map]
  exact integer_mem_scalars hk (hc i)

end ZilberPink.HeightBox
