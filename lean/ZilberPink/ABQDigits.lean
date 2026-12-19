import ZilberPink.ABQShift
import ZilberPink.ABQTransfer
import ZilberPink.Residue
import ZilberPink.HeightPartial

/-!
# Shifts of vanishing normalized length

Powers of two at a given number of digits have subpower
growth precisely when the normalized length tends to zero.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

open Filter
open scoped Topology

variable {l : Filter ℕ} {u s N : ℕ → ℕ}

theorem digits_le_iff {k : ℝ} (hk : 1 < k) (m : ℕ) (r : ℝ) :
    digits k m ≤ r ↔ (2:ℝ)^m ≤ k^r := by
  rw [digits,div_le_iff₀ (Real.log_pos hk),← Real.log_pow,← Real.log_rpow (zero_lt_one.trans hk),
    Real.log_le_log_iff (by positivity) (by positivity)]

theorem digits_tendsto_iff (hu : Tendsto u l atTop) :
    Tendsto (fun i => digits (u i) (s i)) l (𝓝 0) ↔ Subpower l (fun i => 2^(s i)) u := by
  have hk : ∀ᶠ i in l, 1 < (u i : ℝ) := (hu.eventually (eventually_gt_atTop 1)).mono fun _ h => by exact_mod_cast h
  rw [subpower_iff_rpow hu,tendsto_order]
  constructor
  · intro h r hr
    filter_upwards [hk,h.2 r hr] with i hki hi
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (digits_le_iff hki _ _).mp hi.le
  intro h
  constructor
  · intro r hr
    filter_upwards [hk] with i hi
    exact hr.trans_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) (Real.log_pos hi).le)
  intro r hr
  filter_upwards [hk,h (r/2) (half_pos hr)] with i hki hi
  rw [Nat.cast_pow,Nat.cast_ofNat] at hi
  exact ((digits_le_iff hki _ _).mpr hi).trans_lt (half_lt_self hr)

theorem subpower_cost (hu : Tendsto u l atTop) (h : Subpower l N u) (hi : ∀ᶠ i in l, N i ≠ 0) (q t : ℕ) :
    Subpower l (fun i => 2^subgroupCost q (N i) t) u := by
  have hb := (subpower_const hu (2^((2*q+t)*q))).mul (h.pow (q^2))
  intro k
  filter_upwards [hi,hb k] with i hi' hbi
  exact (Nat.pow_le_pow_left (pow_cost_le q _ t hi') k).trans hbi

end
end ZilberPink.DyadicOrbit
