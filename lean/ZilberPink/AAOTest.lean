import ZilberPink.AAKValue
import ZilberPink.AAKBound
import ZilberPink.GridSampling

/-!
# Separating all affine tests simultaneously on a rational grid
-/

namespace ZilberPink.Precision

open Sampling Separation MvPolynomial Filter

variable {d k : ℕ}

theorem test_split {p : MvPolynomial (Fin (d+1)) ℂ} (hp : p ∈ tests (Fin (d+1)) k) (i : ℕ) :
    (finSuccEquiv ℂ d p).coeff i ∈ tests (Fin d) k := by
  obtain ⟨K,hK,hF,σ,q,hr,hd,hq,rfl⟩ := hp
  letI := hK
  letI := hF
  refine ⟨K,hK,hF,σ,(finSuccEquiv K d q).coeff i,hr,?_,?_,?_⟩
  · by_cases he : (finSuccEquiv K d q).coeff i = 0
    · simp [he]
    exact ((Nat.le_add_right ..).trans (totalDegree_coeff_finSuccEquiv_add_le _ _ he)).trans hd
  · intro e
    rw [finSuccEquiv_coeff_coeff]
    exact hq _
  ext e
  simp only [finSuccEquiv_coeff_coeff,coeff_map]

/-- The common grid denominator has polynomially bounded logarithm. -/
theorem exists_test_grid (d k : ℕ) (hk : 2 ≤ k) :
    ∃ x : Fin d → ℂ, ‖x‖ ≤ 1 ∧ AlgebraicBudget x (k^(5*(2+d)+1)) ∧
      ∀ p ∈ tests (Fin d) k, p ≠ 0 → eval x p ≠ 0 := by
  classical
  let b := 5*(2+d)
  let F := (tests_finite (Fin d) k).toFinset.erase 0
  have hm (p : MvPolynomial (Fin d) ℂ) : p ∈ F ↔ p ≠ 0 ∧ p ∈ tests (Fin d) k := by
    simp [F]
  have hc : F.card ≤ 2^(k^b) := by
    refine (Finset.card_le_card (Finset.erase_subset _ _)).trans ?_
    simpa only [Set.ncard_eq_toFinset_card _ (tests_finite (Fin d) k),Fintype.card_fin] using
      tests_card (Fin d) hk
  have hb : k ≤ k^b := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < k) (by unfold b; omega : 1 ≤ b)
  have hd : (∑ p ∈ F, p.totalDegree) < 2^(k^(b+1)) := calc
    _ ≤ ∑ _p ∈ F, k := Finset.sum_le_sum fun p hp => degree_le_of_test ((hm p).mp hp).2
    _ ≤ 2^(k^b) * k := by simpa using Nat.mul_le_mul_right k hc
    _ < 2^(k^b) * 2^k := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
    _ ≤ _ := by
      rw [← pow_add,pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith only [hb,hk])
  obtain ⟨x,hx,_,h₁,h₂⟩ := GridSampling.exists_dyadic F (fun p hp => ((hm p).mp hp).1)
    (fun _ => 0) 0 (k^(b+1)) hd
  simp only [zero_add,pow_zero,div_one] at hx h₁ h₂
  refine ⟨fun i => (x i : ℂ),(pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => (h₁ i).le),?_,
    fun p hp hn => h₂ p ((hm p).mpr ⟨hn,hp⟩)⟩
  let K := (⊥ : CoeffField)
  have : NumberField K := NumberField.of_module_finite ℚ K
  refine ⟨K,inferInstance,2^(k^(b+1)),?_,by positivity,le_rfl,fun i => ?_⟩
  · rw [show Module.finrank ℚ K = 1 by simp [K]]
    exact one_le_pow₀ (by omega)
  refine ⟨(x i : K),by simp,?_,fun σ => ?_⟩
  · obtain ⟨j,_,he⟩ := hx i
    rw [he,GridSampling.offset,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by positivity))]
    simpa using isIntegral_algebraMap (A := K) (x := (j : ℤ))
  rw [map_ratCast]
  exact (h₁ i).le.trans (one_le_pow₀ (by norm_num))

theorem exists_separated_grid (d : ℕ) :
    ∃ c : ℕ, ∀ᶠ k in atTop, ∃ x : Fin d → ℂ, ∀ p ∈ tests (Fin d) k,
      ‖eval x p‖ ≤ Real.exp ((k : ℝ)^c) ∧ (p ≠ 0 → Real.exp (-((k : ℝ)^c)) ≤ ‖eval x p‖) := by
  obtain ⟨c,hc⟩ := algebraic_value_lower d (5*(2+d)+1)
  refine ⟨max c 3,?_⟩
  filter_upwards [hc,eventually_ge_atTop d,eventually_ge_atTop 3] with k hc hdk hk
  obtain ⟨x,hx,hB,he⟩ := exists_test_grid d k (by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  refine ⟨x,fun p hp => ⟨(test_abs_le hk hdk hp (hx.trans hk')).trans ?_,
    fun hn => le_trans ?_ (hc x hB p hp (he p hp hn))⟩⟩
  · refine (two_pow_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ hk' (le_max_right ..)
  exact Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_right₀ hk' (le_max_left ..)))

end ZilberPink.Precision
