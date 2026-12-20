import ZilberPink.CuspGeneralPrincipal
import ZilberPink.CuspBranchesPair

/-!
# An oblique binomial of arbitrary nonzero algebraic coefficient
-/

namespace ZilberPink.Legendre.CuspGeneral

open Filter CM Delta Set CuspBalance CuspBranches RatioLog
open scoped Topology
noncomputable section

theorem algebraic_norm {u : ℂ} (h : IsAlgebraic ℚ u) : IsAlgebraic ℚ (‖u‖:ℂ) := by
  have hu := h.isIntegral
  have hv : IsIntegral ℚ ((starRingEnd ℂ) u) := hu.map (starRingEnd ℂ).toRatAlgHom
  have ht := hu.mul hv
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow] at ht
  exact (IsIntegral.of_pow (by decide : 0 < 2) ht).isAlgebraic

variable {d e : ℕ}

private theorem gap_left (hd : 0 < d) (he : 0 < e) {U : ℝ}
    (hU : 0 < U) (hne : U ≠ 1) (halg : IsAlgebraic ℚ (U:ℂ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ y ∈ exceptional, discIndex y ≤ n →
      max (size (modulus n)^d) (size (jInvariant y)^e) ≤ K*rate n*|‖modulus n‖^d - U*‖jInvariant y‖^e| := by
  obtain ⟨K,hK,h⟩ := principal_gap hd he hU hne halg
  refine ⟨K,hK,?_⟩
  filter_upwards [h,principal_large 768 1 0] with n hn hp y hy hm
  have hl : 1 ≤ ‖modulus n‖ := by simpa only [pow_zero,mul_one,modulus] using hp.le
  have hJ := J_patch _ (Patch.covers hy.1 hy.2.1)
  have ht := hn _ hm _ (primitivePoints_subset _ (mem_discIndex hy).2)
  rw [hJ] at ht
  rw [size,max_eq_right hl,size]
  rcases le_total 1 ‖jInvariant y‖ with hu | hu
  · rwa [max_eq_right hu]
  rw [max_eq_left hu,one_pow,max_eq_left (one_le_pow₀ hl)]
  exact (le_max_left ..).trans ht

private theorem binomial_left (hd : 0 < d) (he : 0 < e) {u : ℂ}
    (hU : u ≠ 0) (hne : ‖u‖ ≠ 1) (halg : IsAlgebraic ℚ u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ y ∈ exceptional, discIndex y ≤ n →
      max (size (modulus n)^d) (size (jInvariant y)^e) ≤ K*rate n*‖modulus n^d - u*jInvariant y^e‖ := by
  obtain ⟨K,hK,h⟩ := gap_left hd he (norm_pos_iff.mpr hU) hne (algebraic_norm halg)
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with n hn y hy hm
  have hh := abs_norm_sub_norm_le (modulus n^d) (u*jInvariant y^e)
  rw [norm_pow,norm_mul,norm_pow] at hh
  exact (hn y hy hm).trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hK.le (rate_pos n).le))

theorem gap_factor (hd : 0 < d) (he : 0 < e) {u : ℂ} (hu : u ≠ 0) (halg : IsAlgebraic ℚ u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : ℂ, Dominant n x y →
      ¬ Matched (limitDet d e) (jInvariant x) (jInvariant y) →
      max (size (jInvariant x)^d) (size (jInvariant y)^e) ≤ K*rate n*‖jInvariant x^d - u*jInvariant y^e‖ := by
  by_cases hU : ‖u‖ = 1
  · obtain ⟨K,hK,h⟩ := CuspBranches.gap_factor hd he
    refine ⟨K,hK,?_⟩
    filter_upwards [h] with n hn x y hxy hm
    refine (hn x y hxy hm u hU).trans ?_
    gcongr
    exact le_rate n
  have hI : ‖u⁻¹‖ ≠ 1 := by simpa using hU
  obtain ⟨A,hA,ha⟩ := binomial_left hd he hu hU halg
  obtain ⟨B,hB,hb⟩ := binomial_left he hd (inv_ne_zero hu) hI halg.inv
  refine ⟨max A (B*‖u⁻¹‖),hA.trans_le (le_max_left ..),?_⟩
  filter_upwards [ha,hb] with n ha hb x y h _
  have hn := rate_pos n
  rcases h with ⟨hx,hy,h₁,h₂,hl | hl⟩
  · rw [hl]
    refine (ha y hy h₂).trans ?_
    gcongr
    exact le_max_left ..
  rw [hl,max_comm (size _ ^ d)]
  have ht := hb x hx h₁
  rw [show modulus n^e - u⁻¹*jInvariant x^d = -(u⁻¹*(jInvariant x^d - u*modulus n^e)) by
    rw [mul_sub,← mul_assoc,inv_mul_cancel₀ hu,one_mul,neg_sub],norm_neg,norm_mul] at ht
  refine ht.trans ?_
  rw [show B*rate n * (‖u⁻¹‖*‖jInvariant x^d-u*modulus n^e‖) =
    (B*‖u⁻¹‖)*rate n*‖jInvariant x^d-u*modulus n^e‖ by ring]
  gcongr
  exact le_max_right ..

end
end ZilberPink.Legendre.CuspGeneral
