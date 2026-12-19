import ZilberPink.ThermalScale

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory

/-- The cost in excess of the horizontal distance is zero on the axis. -/
theorem extra_distance {R : ℝ} (hR : 0 < R) (y : ℝ) :
    2*R*(Real.sqrt (R^2+y^2)-R) ≤ y^2 := by
  have he := Real.sq_sqrt (show 0 ≤ R^2+y^2 by positivity)
  nlinarith only [he,sq_nonneg (Real.sqrt (R^2+y^2)-R)]

variable {J : Type*} [Fintype J] (t : Scale)

/-- The logarithmic dimension budget used for gathering ignores all
stationary ordinary factors. -/
theorem Scale.gather {C τ : ℝ} {y d : J → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hy : ∀ j, |y j| ≤ C*τ*t.k)
    (hw : τ^2 * ∑ j ∈ Finset.univ.filter (fun j => y j ≠ 0), d j ≤ C*t.r) :
    (∑ j, Real.sqrt (t.signal^2+(y j)^2) * d j) ≤
      t.signal*(∑ j, d j) + (C^3/2)*t.signal := by
  let R := t.signal
  have hp : 0 < R := t.signal_pos
  have hs : R^2 = t.k^2*t.r := by rw [show R = t.k*Real.sqrt t.r from rfl,mul_pow,Real.sq_sqrt t.r_pos.le]
  have hj (j : J) : 2*R*(Real.sqrt (R^2+(y j)^2)*d j - R*d j) ≤
      (C*τ*t.k)^2 * (if y j ≠ 0 then d j else 0) := by
    by_cases hn : y j = 0
    · simp [hn,Real.sqrt_sq hp.le]
    rw [if_pos hn]
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
    rw [sq_abs] at hb
    linarith only [mul_le_mul_of_nonneg_right ((extra_distance hp _).trans hb) (hd j)]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_filter] at ht
  have hb : (C*τ*t.k)^2 * ∑ j ∈ Finset.univ.filter (fun j => y j ≠ 0), d j ≤ C^3*R^2 := by
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg (C*t.k))]
  exact le_of_mul_le_mul_left (by linarith only [ht,hb]) (show 0 < 2*R by positivity)

/-- The two-site bound after gathering, ordinary transport, and the
remaining flag and score costs together bound the geometric target. -/
theorem Sectors.center_bound {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Sectors μ I) (t : Scale) {C B : ℝ} {y d : J → ℝ}
    (hC : 0 ≤ C) (hd : ∀ j, 0 ≤ d j) (he : ∑ j, d j = S.logD)
    (hy : ∀ j, |y j| ≤ C*S.tau*t.k)
    (hw : S.tau^2 * ∑ j ∈ Finset.univ.filter (fun j => y j ≠ 0), d j ≤ C*t.r)
    (hl : -B*t.signal ≤ S.spectrum.floor)
    (hu : ∀ i, S.geometric (2*t.signal) i + S.score i ≤
      t.signal*(S.logD+S.logQ) + (∑ j, Real.sqrt (t.signal^2+(y j)^2) * d j) + B*t.signal) :
    |S.spectrum.center| ≤ (B+C^3/2)*t.signal := by
  have hp := t.signal_pos
  have hh : 0 < 2*t.signal := by positivity
  have hm := t.gather hd hy hw
  rw [he] at hm
  rw [abs_le]
  constructor
  · linarith only [S.spectrum.floor_le,hl,mul_nonneg (pow_nonneg hC 3) hp.le]
  refine (S.spectrum.center_le hh).trans (S.spectrum.height_le hh fun i => ?_)
  have hx := hu i
  unfold geometric at hx
  linarith only [hm,hx,mul_nonneg hp.le S.logQ_pos]

end
end ZilberPink.Thermal
