import ZilberPink.RatioLogRoom

/-! Comparing Taylor coefficients before and after clearing a denominator. -/

namespace ZilberPink.Schneider

open CauchyJet RatioLog Filter
open scoped Topology
noncomputable section

variable {p q g : ℂ → ℂ} {r : ℕ}

theorem coefficient_eq (h : p =ᶠ[𝓝 0] q) (r : ℕ) : coefficient p r = coefficient q r := by
  rw [coefficient,coefficient,h.iteratedDeriv_eq]

theorem coefficient_sub (hp : AnalyticAt ℂ p 0) (hq : AnalyticAt ℂ q 0) (r : ℕ) :
    coefficient (fun z => p z - q z) r = coefficient p r - coefficient q r := by
  rw [coefficient,coefficient,coefficient,iteratedDeriv_fun_sub hp.contDiffAt hq.contDiffAt,smul_sub]

theorem coefficient_cancel (hg : AnalyticAt ℂ g 0) (hp : AnalyticAt ℂ p 0) (hq : AnalyticAt ℂ q 0)
    (hz : ∀ j ≤ r, coefficient q j = 0) :
    coefficient (fun z => g z * p z) r = coefficient (fun z => g z * (p z - q z)) r := by
  have he (j : ℕ) (hj : j ≤ r) : iteratedDeriv j q 0 = 0 := by
    have ht := hz j hj
    rw [coefficient,smul_eq_mul,mul_eq_zero] at ht
    exact ht.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero))
  rw [coefficient,coefficient,iteratedDeriv_fun_mul hg.contDiffAt hp.contDiffAt,
    iteratedDeriv_fun_mul hg.contDiffAt (hp.fun_sub hq).contDiffAt]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_fun_sub hp.contDiffAt hq.contDiffAt,he (r-j) (Nat.sub_le _ _),sub_zero]

theorem coefficient_cost {A B m : ℕ} {ρ M : ℝ} (h : DiskBound p ρ (b B*M)) (hM : 0 ≤ M)
    (hρ : ρ⁻¹ ≤ b m) (hc : B + m*r ≤ A) : ‖coefficient p r‖ ≤ b A*M := by
  refine (h.coefficient_le r).trans ?_
  rw [div_eq_mul_inv,← inv_pow,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hM
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr h.pos.le) hρ r) (b_pos B).le).trans ?_
  rw [← b_mul,← b_add]
  exact b_mono hc

theorem disk_mono {R ρ B C : ℝ} (h : DiskBound p R B) (h₁ : 0 < ρ) (h₂ : ρ ≤ R) (h₃ : B ≤ C) :
    DiskBound p ρ C :=
  ⟨h₁,fun z hz => h.analytic z (hz.trans h₂),fun z hz => (h.bound z (hz.trans h₂)).trans h₃⟩

theorem quotient_bound {ρ B C K : ℝ} (h : DiskBound p ρ B) (k : DiskBound g ρ C)
    (hk : ∀ z : ℂ, ‖z‖ ≤ ρ → 1 ≤ K*‖g z‖) : DiskBound (fun z => p z / g z) ρ (K*B) := by
  have hg (z) (hz : ‖z‖ ≤ ρ) : g z ≠ 0 := by
    intro hn
    have ht := hk z hz
    norm_num [hn] at ht
  refine ⟨h.pos,fun z hz => (h.analytic z hz).div (k.analytic z hz) (hg z hz),fun z hz => ?_⟩
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hg z hz)),mul_right_comm]
  exact (h.bound z hz).trans (le_mul_of_one_le_left h.nonneg (hk z hz))

end
end ZilberPink.Schneider
