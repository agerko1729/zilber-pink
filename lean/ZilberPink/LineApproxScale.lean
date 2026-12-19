import ZilberPink.FineScale

/-!
# Exponents for a strict saving in the depth estimate

The small polynomial test is available up to a fixed
positive power. Both the auxiliary degree and
logarithmic Mahler measure stay below a strictly
smaller power than the fine scale.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Filter
open scoped Topology

theorem scale_loss (C : ℝ) {s r : ℝ} (h : s < r) :
    ∀ᶠ v : ℝ in atTop, C*v^s ≤ v^r := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (sub_pos.mpr h)).eventually
    (eventually_ge_atTop C)] with v hv hc
  calc
    _ ≤ v^(r-s)*v^s := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hv,sub_add_cancel]

private theorem log_loss {κ s : ℝ} (hk : 0 < κ) (hs : κ < s) :
    ∀ᶠ v : ℝ in atTop, 4*(v^κ*Real.log (v^κ)) ≤ v^s := by
  have h := (isLittleO_log_rpow_atTop (sub_pos.mpr hs)).tendsto_div_nhds_zero.eventually
    (gt_mem_nhds (show (0:ℝ)<1/(4*κ) by positivity))
  filter_upwards [eventually_gt_atTop (0:ℝ),h] with v hv h
  have he := (div_lt_div_iff₀ (Real.rpow_pos_of_pos hv _) (show 0<4*κ by positivity)).mp h
  have hh := mul_le_mul_of_nonneg_right he.le (Real.rpow_pos_of_pos hv κ).le
  rw [one_mul,← Real.rpow_add hv,sub_add_cancel] at hh
  rw [Real.log_rpow hv]
  linarith only [hh]

theorem exists_exponents {κ r : ℝ} (hr : 0 < r) (hk : r < κ) {m : ℕ} (hm : 0 < m) :
    ∃ b s : ℝ, r < b ∧ b < κ ∧ 0 < s ∧
      ∀ᶠ v : ℝ in atTop, 4*(v^κ*Real.log (v^κ)) ≤ (v^b)^2 ∧
        2*(v^κ*Real.log (v^κ)) ≤ v^b * v^s ∧ ((⌈2*v^s⌉₊:ℝ)^m ≤ v) := by
  have h₀ : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨s,hs,hs'⟩ := exists_between (one_div_pos.mpr h₀)
  have hκ := hr.trans hk
  obtain ⟨b,hb,hb'⟩ := exists_between (show max r (max (κ-s) (κ/2)) < κ by
    exact max_lt hk (max_lt (by linarith) (by linarith)))
  obtain ⟨h₁,h₂,h₃⟩ := (max_lt_iff.mp hb).imp_right max_lt_iff.mp
  refine ⟨b,s,h₁,hb',hs,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),log_loss hκ (show κ<b+b by linarith),
    log_loss hκ (show κ<b+s by linarith),scale_loss 3 hs'] with v hv ha hb hc
  have hv' := zero_lt_one.trans_le hv
  rw [Real.rpow_add hv',← pow_two] at ha
  rw [Real.rpow_add hv'] at hb
  have hz := mul_nonneg (Real.rpow_nonneg hv'.le κ) (Real.log_nonneg (Real.one_le_rpow hv hκ.le))
  refine ⟨ha,by linarith only [hz,hb],?_⟩
  calc
    _ ≤ (v^(1/(m:ℝ)))^m := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*v^s by positivity),Real.one_le_rpow hv hs.le]
    _ = v := by rw [← Real.rpow_natCast,← Real.rpow_mul hv'.le,div_mul_cancel₀ _ h₀.ne',Real.rpow_one]

end
end ZilberPink.Precision.LineApprox
