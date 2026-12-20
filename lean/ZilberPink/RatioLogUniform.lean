import ZilberPink.RatioLogBound
import ZilberPink.RatioLogFormat

/-!
# A uniform transcendence measure for one fixed ratio of logarithms
-/

namespace ZilberPink.RatioLog

open Filter Set CauchyJet
open scoped Topology
noncomputable section

theorem power_large (A : ℝ) (k : ℕ) : ∀ᶠ m : ℕ in atTop, A * (m:ℝ)^k < b m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with m hm
  rw [← mul_div_assoc] at hm
  exact (div_lt_one (b_pos m)).mp hm

/-- A fixed logarithm of an algebraic number of infinite multiplicative
order, divided by a nonzero exponential period of norm at least one,
has uniform separation from algebraic numbers of bounded degree and
bounded denominator and house. -/
theorem separation {w γ : ℂ} (hw : Complex.exp w = 1) (hp : 1 ≤ ‖w‖)
    (ha : IsAlgebraic ℚ (Complex.exp (w*γ))) (hi : Function.Injective (fun s : ℕ => Complex.exp (w*γ)^s))
    (D : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ β : ℂ, Bounded β D m → (b (m^12))⁻¹ < ‖β-γ‖ := by
  obtain ⟨d,l,hα⟩ := exists_bounded ha
  obtain ⟨t,ht⟩ := exists_nat_gt (16*‖w‖*(1+‖γ‖)/Real.log 2)
  let k := max (max (d*D) l) t
  have hk : 16*‖w‖*(1+‖γ‖) ≤ k*Real.log 2 := by
    apply (div_le_iff₀ (by positivity)).mp
    exact ht.le.trans (Nat.cast_le.mpr (le_max_right ..))
  have he := hα.mono le_rfl (show l ≤ k from (le_max_right ..).trans (le_max_left ..))
  filter_upwards [eventually_ge_atTop (3*cost k+4),power_large 16 5,power_large (max ‖w‖ ‖γ‖) 0]
    with m hm hb hn β hβ
  rw [pow_zero,mul_one] at hn
  obtain ⟨F,hF,x,y,hx,hy,hd,⟨C⟩⟩ := he.join hβ
  letI := hF
  let σ := algebraMap F ℂ
  have hX : σ x = Complex.exp (w*γ) := hx
  have hY : σ y = β := hy
  have hf : Frequencies w γ (σ x) k m :=
    ⟨hw,hp,(le_max_left ..).trans hn.le,(le_max_right ..).trans hn.le,hX.symm,hk⟩
  have hj : Function.Injective (fun s : ℕ => x^s) := by
    intro i j hh
    apply hi
    simpa only [map_pow,hX] using congrArg σ hh
  have hk' : Module.finrank ℚ F ≤ k := hd.trans ((le_max_left ..).trans (le_max_left ..))
  have hb' : 16*m^5 ≤ 2^m := by unfold b at hb; exact_mod_cast hb.le
  rw [← hY]
  exact quantitative C σ hf hj hk' hm hb'

theorem transcendental {w γ : ℂ} (hw : Complex.exp w = 1) (hp : 1 ≤ ‖w‖)
    (ha : IsAlgebraic ℚ (Complex.exp (w*γ))) (hi : Function.Injective (fun s : ℕ => Complex.exp (w*γ)^s)) :
    Transcendental ℚ γ := by
  intro hh
  obtain ⟨d,t,ht⟩ := exists_bounded hh
  obtain ⟨m,hm,he⟩ := ((separation hw hp ha hi d).and (eventually_ge_atTop t)).exists
  have h := hm γ (ht.mono le_rfl he)
  rw [sub_self,norm_zero] at h
  exact h.not_ge (inv_nonneg.mpr (b_pos _).le)

end
end ZilberPink.RatioLog
