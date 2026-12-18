import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# The two changes of scale in §7.1

These estimates concern the exponents only. No arithmetic approximation
or existence of separated parameters is assumed as a theorem here.
-/

namespace ZilberPink.Energy

open Filter Asymptotics
open scoped Topology

/-- The precision obtained on the approximating curves. -/
noncomputable def curvePrecision (β t : ℝ) : ℕ := ⌊t ^ β⌋₊

theorem curvePrecision_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun t => (curvePrecision β t : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [(tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop (a + 1))] with t ht
  unfold curvePrecision
  linarith [Nat.lt_floor_add_one (t ^ β)]

/-- Passing from the original scale to the floored precision preserves
the subpower complexity bound required by `eventual_character_lifting`. -/
theorem curvePrecision_subpower {ι : Type*} {l : Filter ι} {ℓ D : ι → ℝ} {β : ℝ}
    (hℓ : Tendsto ℓ l atTop) (hβ : 0 < β)
    (ho : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (ℓ i))) :
    (fun i => Real.log (D i)) =o[l] (fun i => Real.log (curvePrecision β (ℓ i))) := by
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [ho.bound (by positivity : 0 < ε * β / 2),
    hℓ.eventually (eventually_ge_atTop 1),
    ((curvePrecision_tendsto hβ).comp hℓ).eventually (eventually_ge_atTop 2)] with i h hi hm
  let m : ℝ := curvePrecision β (ℓ i)
  change 2 ≤ m at hm
  have hlf : ℓ i ^ β < m + 1 := Nat.lt_floor_add_one _
  have hs : ℓ i ^ β ≤ m ^ 2 := by nlinarith
  have hh := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans_le hi) β) hs
  rw [Real.log_rpow (zero_lt_one.trans_le hi), Real.log_pow, Nat.cast_ofNat] at hh
  rw [Real.norm_of_nonneg (Real.log_nonneg hi)] at h
  change ‖Real.log (D i)‖ ≤ ε * ‖Real.log m‖
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ m))]
  linarith [mul_le_mul_of_nonneg_left hh hε.le]

/-- The exponent in the separation estimate at `M = ⌈K^κ⌉` is negligible
compared with `K^(1-κ)`. -/
theorem separation_scale {κ c : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hκ' : κ < 1 / (c + 1)) :
    (fun K : ℝ => (⌈K ^ κ⌉₊ : ℝ) ^ c) =o[atTop] (fun K : ℝ => K ^ (1 - κ)) := by
  have hd : 0 < 1 - κ - κ * c := by
    have h := (lt_div_iff₀ (by positivity : 0 < c + 1)).1 hκ'
    linarith
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop ((2 : ℝ) ^ c / ε))] with K hK hpow
  have hK0 := zero_lt_one.trans_le hK
  have h₁ := Real.one_le_rpow hK hκ.le
  have h₂ := Nat.ceil_lt_add_one (Real.rpow_nonneg hK0.le κ)
  have hm : (⌈K ^ κ⌉₊ : ℝ) ≤ 2 * K ^ κ := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * K ^ κ) ^ c := Real.rpow_le_rpow (by positivity) hm hc.le
    _ = (2 : ℝ) ^ c * K ^ (κ * c) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hK0.le]
    _ ≤ (K ^ (1 - κ - κ * c) * ε) * K ^ (κ * c) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 hpow) (by positivity)
    _ = ε * (K ^ (1 - κ - κ * c) * K ^ (κ * c)) := by ring
    _ = _ := by rw [← Real.rpow_add hK0, sub_add_cancel]

end ZilberPink.Energy
