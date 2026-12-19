import ZilberPink.ADEMatch

/-! # Powers of two diverging heights -/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Filter
open scoped Topology

variable {α : Type*} {l : Filter α} {x y : α → ℝ}

theorem neg_limit (hx : Tendsto x l atTop) {k : ℤ} (hk : k < 0) :
    Tendsto (fun b => x b ^ k) l (𝓝 0) := by
  obtain ⟨d,hd⟩ : ∃ d : ℕ, k = -((d+1:ℕ):ℤ) := ⟨(-k-1).toNat,by omega⟩
  simpa only [hd,Function.comp_apply,zpow_neg,zpow_natCast,inv_pow,zero_pow (Nat.succ_ne_zero d)] using
    (tendsto_inv_atTop_zero.comp hx).pow (d+1)

theorem nonpos_limit (hx : Tendsto x l atTop) {k : ℤ} (hk : k ≤ 0) :
    Tendsto (fun b => x b ^ k) l (𝓝 (if k = 0 then 1 else 0)) := by
  rcases hk.lt_or_eq with h|rfl
  · rw [if_neg h.ne]; exact neg_limit hx h
  simp only [ite_true,zpow_zero]
  exact tendsto_const_nhds

private theorem combine_powers {x y : ℝ} (hx : x ≠ 0) (i j : ℤ) :
    x^(i+j) * (x/y)^(-j) = x^i * y^j := by
  rw [zpow_add₀ hx,div_zpow,zpow_neg,zpow_neg,div_inv_eq_mul,mul_assoc,← mul_assoc (x^j),
    mul_inv_cancel₀ (zpow_ne_zero _ hx),one_mul]

theorem two_powers (hx : Tendsto x l atTop) {c : ℝ} (hr : Tendsto (fun b => x b/y b) l (𝓝 c))
    {i j : ℤ} (he : i+j ≤ 0) (hc : c ≠ 0 ∨ j ≤ 0) (C : ℝ) :
    Tendsto (fun b => C*x b^i*y b^j) l (𝓝 (C * (if i+j = 0 then 1 else 0) * c^(-j))) := by
  have hs : Tendsto (fun b => (x b/y b)^(-j)) l (𝓝 (c^(-j))) := by
    rcases hc with hc|hc
    · exact hr.zpow₀ _ (Or.inl hc)
    rw [← Int.toNat_of_nonneg (neg_nonneg.mpr hc)]
    simpa only [zpow_natCast] using hr.pow (-j).toNat
  refine (((nonpos_limit hx he).const_mul C).mul hs).congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with b hb
  rw [mul_assoc,combine_powers hb.ne',← mul_assoc]

theorem decay_of_sq {u : α → ℂ} {f : α → ℝ} (h : ∀ᶠ b in l, ‖u b‖^2 ≤ f b)
    (hf : Tendsto f l (𝓝 0)) : Tendsto u l (𝓝 0) := by
  have ht := (Real.continuous_sqrt.tendsto 0).comp hf
  rw [Real.sqrt_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h] with x hx
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hx)).mpr hx

end ZilberPink.Coordinates.SplitLimit.GradedEnd
