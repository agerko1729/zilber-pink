import ZilberPink.Energy.Scales

/-!
# Comparing return cost and digit band width

The height divided by packet mass is bounded in terms of the marking
cover degree. Only the increase in depth enters its cost.
-/

namespace ZilberPink.Trace
open Filter
noncomputable section

def width (θ K : ℝ) : ℕ := ⌊θ * Real.log K / Real.log 2⌋₊

theorem width_le {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 1 ≤ K) :
    (width θ K : ℝ) ≤ θ * Real.log K / Real.log 2 :=
  Nat.floor_le (div_nonneg (mul_nonneg hθ (Real.log_nonneg hK)) (Real.log_pos (by norm_num)).le)

theorem width_large {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ K : ℝ in atTop, 1 ≤ width θ K ∧ θ / (2 * Real.log 2) * Real.log K ≤ width θ K := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * Real.log 2 / θ))]
    with K hK
  have hd : (2:ℝ) ≤ θ * Real.log K / Real.log 2 :=
    (le_div_iff₀ hl).mpr (by simpa only [mul_comm] using (div_le_iff₀ hθ).mp hK)
  have h : θ * Real.log K / Real.log 2 < width θ K + 1 := Nat.lt_floor_add_one _
  constructor
  · exact_mod_cast (show (1 : ℝ) ≤ width θ K by linarith)
  · rw [show θ / (2 * Real.log 2) * Real.log K = θ * Real.log K / Real.log 2 / 2 by ring]
    linarith

theorem index_cost {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 1 ≤ K) (c L : ℕ) :
    (2 : ℝ)^(L*(c+2*width θ K)) ≤ 2^(L*c) * K^(2*L*θ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < K := zero_lt_one.trans_le hK
  rw [mul_add, pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_rpow hpos, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have h := (le_div_iff₀ hl).mp (width_le hθ hK)
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)*L by positivity)]

/-- The required smallness is uniform in the height, mass and first
differing digit satisfying the return and precision bounds. -/
theorem packet_small {θ α β : ℝ} (hθ : 0 ≤ θ) (hβ : 0 ≤ β) (c L : ℕ)
    (hexp : α + β + 2*L*θ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, ∀ (h δ : ℝ) (t : ℕ), 0 ≤ h → 0 < δ →
      t ≤ max (width θ K) (Energy.curvePrecision β K) + c →
      (1+h+Real.log K)/δ ≤ (2:ℝ)^(L*(c+2*width θ K)) * K^α →
      (1+h+Real.log K+(t+width θ K : ℕ))/(δ*K) < ε := by
  let A := 2 + (c : ℝ) + 2 * θ / Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by positivity
  let d := 1 - (α + β + 2*L*θ)
  have hd : 0 < d := sub_pos.mpr hexp
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hd).eventually
    (eventually_gt_atTop (A * 2^(L*c) / ε))] with K hK hb h δ t hh hδ ht hp
  have hK' := zero_lt_one.trans_le hK
  let u := 1+h+Real.log K
  have hu : 1 ≤ u := by dsimp [u]; linarith [Real.log_nonneg hK]
  have hr : 1 ≤ K^β := Real.one_le_rpow hK hβ
  let v := K^β * u
  have hv : u ≤ v := le_mul_of_one_le_left (by linarith) hr
  have hv' : K^β ≤ v := le_mul_of_one_le_right (by positivity) hu
  have hwidth : (width θ K : ℝ) ≤ (θ / Real.log 2) * v := by
    calc
      _ ≤ θ * Real.log K / Real.log 2 := width_le hθ hK
      _ = θ / Real.log 2 * Real.log K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by dsimp [u]; linarith) hv) (by positivity)
  have hq : (Energy.curvePrecision β K : ℝ) ≤ v :=
    (Nat.floor_le (Real.rpow_nonneg hK'.le β)).trans hv'
  have hc : (c : ℝ) ≤ c * v := le_mul_of_one_le_right (by positivity) (hu.trans hv)
  have ht' : (t : ℝ) ≤ width θ K + (Energy.curvePrecision β K : ℝ) + c := by
    exact_mod_cast (show t ≤ width θ K + Energy.curvePrecision β K + c by omega)
  have hu' : u + (t + width θ K : ℕ) ≤ A * v := by
    rw [Nat.cast_add]
    rw [show A*v = v + v + c*v + 2*((θ / Real.log 2)*v) by unfold A; ring]
    linarith only [hv,hwidth,hq,hc,ht']
  have hret : u ≤ δ * (2^(L*c) * K^(2*L*θ) * K^α) := by
    rw [mul_comm δ]
    apply (div_le_iff₀ hδ).mp
    exact hp.trans (mul_le_mul_of_nonneg_right (index_cost hθ hK c L) (by positivity))
  apply (div_lt_iff₀ (mul_pos hδ hK')).mpr
  calc
    _ ≤ A * v := hu'
    _ ≤ A * (K^β * (δ * (2^(L*c) * K^(2*L*θ) * K^α))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hret (by positivity)) hA.le
    _ = (A * 2^(L*c)) * (δ * K^(α+β+2*L*θ)) := by rw [Real.rpow_add hK',Real.rpow_add hK']; ring
    _ < (K^d * ε) * (δ * K^(α+β+2*L*θ)) :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hb) (by positivity)
    _ = ε * (δ * (K^d * K^(α+β+2*L*θ))) := by ring
    _ = _ := by rw [← Real.rpow_add hK', show d + (α+β+2*L*θ) = 1 by unfold d; ring, Real.rpow_one]

end
end ZilberPink.Trace
