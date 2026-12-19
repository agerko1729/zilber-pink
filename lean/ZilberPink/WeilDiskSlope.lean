import ZilberPink.WeilDiskDyadic
import ZilberPink.WeilDiskRank

/-!
# Uniform first-order comparison on horizontal disks

The rank determines the constant for every polarization, horizontal
family and real vector. The estimate uses only the central norm.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {R δ : ℝ}

theorem Distortion.iterate (h : Distortion w a Q H R δ) (hh : OnDisk w a Q H R)
    (hr : 0 < R) (hd : 0 < δ) (hd' : δ ≤ 1/4) (n : ℕ) :
    Distortion w a Q H (R/64^n) (δ*(3/4)^n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hs : R/64^n ≤ R := div_le_self hr.le (one_le_pow₀ (by norm_num))
    have ht : δ*(3/4)^n ≤ 1/4 := (mul_le_of_le_one_right hd.le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans hd'
    have he := ih.refine_bound (hh.mono hs) (by positivity) (by positivity) ht
    rw [pow_succ, pow_succ, ← div_div, show δ * ((3/4)^n * (3/4)) = 3*(δ*(3/4)^n)/4 by ring]
    exact he

theorem exists_real_slope (r : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r),
      OnDisk w a Q H (1/2) → ∀ᶠ z in 𝓝 0, ∀ v : Vec r, star v = v →
        |sq w a Q (H z) v - sq w a Q (H 0) v| ≤ L*‖z‖*sq w a Q (H 0) v := by
  obtain ⟨L,hL,h⟩ := exists_rank_disk_bound r
  let R := (1/2)/L
  have hp : 0 < L := by linarith only [hL]
  have hr : 0 < R := div_pos (by norm_num) hp
  have hr' : R ≤ 1/2 := div_le_self (by norm_num) (by linarith only [hL])
  let s := R/64^16
  have hs : 0 < s := div_pos hr (by positivity)
  have hs' : s ≤ R := div_le_self hr.le (one_le_pow₀ (by norm_num))
  refine ⟨s⁻¹,inv_pos.mpr hs,fun w a Q H hh => ?_⟩
  have hR : L*R = 1/2 := mul_div_cancel₀ _ hp.ne'
  have h₀ : Distortion w a Q H R (1/4) := by
    rw [Distortion,show (1:ℝ)+1/4 = 5/4 by norm_num]
    exact h w a Q H R hr (hh.mono hR.le)
  have h₁ := h₀.iterate (hh.mono hr') hr (by norm_num) le_rfl 16
  have hb := hh.center (by norm_num)
  filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) (show 0 < s/16 by positivity)] with z hz v hv
  have hz' : ‖z‖ ≤ s/16 := by simpa using hz
  have hc := (hh z ((hz'.trans (div_le_self hs.le (by norm_num))).trans (hs'.trans hr'))).self_of_nhds.1
  have ht (u : Vec r) (hu : star u = u) :
      sq w a Q (H z) u ≤ (1 + s⁻¹*‖z‖)*sq w a Q (H 0) u := by
    by_cases hn : u = 0
    · simp [hn,sq,MetricCompact.quadratic]
    have he := h₁.slope (hh.mono (hs'.trans hr')) hs (by positivity) (by norm_num) hu hn hz'
    change sq w a Q (H z) u / sq w a Q (H 0) u - 1 ≤ ‖z‖/s at he
    rw [div_eq_inv_mul ‖z‖] at he
    exact (div_le_iff₀ (sq_pos hb hn)).mp (by linarith only [he])
  have he := ht _ (dual_real hb hv)
  rw [sq_dual hb hv] at he
  rw [abs_le]
  constructor <;> linarith only [he,ht v hv,paired_lower hb hc v hv]

end ZilberPink.Coordinates.DiskMetric
