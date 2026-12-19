import ZilberPink.ThermalSectors

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory

structure Scale where
  k : ℝ
  r : ℝ
  h : ℝ
  m : ℝ
  eta : ℝ
  delta : ℝ
  k_pos : 0 < k
  r_one : 1 ≤ r
  h_pos : 0 ≤ h
  m_pos : 0 ≤ m
  eta_pos : 0 ≤ eta
  eta_le : eta ≤ 1
  delta_pos : 0 < delta

namespace Scale
variable (t : Scale)
def g := Real.sqrt (t.m+t.r)
def signal := t.k * Real.sqrt t.r
def rate := t.g / (t.delta*t.signal) + t.eta*(1+t.h+t.m)/(t.delta*t.k)
def cost := (1+t.h+t.m)/(t.delta*t.k)

theorem g_one : 1 ≤ t.g := by
  rw [g,← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by linarith [t.r_one,t.m_pos])
theorem g_pos : 0 < t.g := zero_lt_one.trans_le t.g_one
theorem r_pos : 0 < t.r := zero_lt_one.trans_le t.r_one
theorem g_sq : t.g^2 = t.m+t.r := Real.sq_sqrt (add_nonneg t.m_pos t.r_pos.le)
theorem signal_pos : 0 < t.signal := mul_pos t.k_pos (Real.sqrt_pos.mpr t.r_pos)
theorem size_pos : 0 < 1+t.h+t.m := by linarith [t.h_pos,t.m_pos]

theorem rate_eq :
    t.rate = (t.g + t.eta * Real.sqrt t.r * (1+t.h+t.m))/(t.delta*t.signal) := by
  unfold rate signal
  have hs := Real.sqrt_pos.mpr t.r_pos
  have hd := t.delta_pos
  have hk := t.k_pos
  field_simp

theorem rate_le : t.rate ≤ 2*t.cost := by
  have h : t.g ≤ (1+t.m)*Real.sqrt t.r := by
    have ha : 0 ≤ 1+t.m := by linarith [t.m_pos]
    rw [← sq_le_sq₀ t.g_pos.le (mul_nonneg ha (Real.sqrt_nonneg _)),t.g_sq,mul_pow,Real.sq_sqrt t.r_pos.le]
    nlinarith only [mul_nonneg (sq_nonneg t.m) t.r_pos.le,
      mul_nonneg t.m_pos (sub_nonneg.mpr t.r_one),t.m_pos]
  have hh := mul_nonneg t.h_pos (Real.sqrt_nonneg t.r)
  have he := mul_le_mul_of_nonneg_right t.eta_le (mul_nonneg (Real.sqrt_nonneg t.r) t.size_pos.le)
  rw [t.rate_eq,div_le_iff₀ (mul_pos t.delta_pos t.signal_pos)]
  have hv : 2*t.cost*(t.delta*t.signal) = 2*(1+t.h+t.m)*Real.sqrt t.r := by
    unfold cost signal
    have hd := t.delta_pos
    have hk := t.k_pos
    field_simp
  rw [hv]
  linarith only [h,hh,he]

end Scale

namespace Sectors
variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : Sectors μ I)

/-- Pointwise tests at fixed scale, replica and cloud index. -/
structure Fits (t : Scale) (C R : ℝ) : Prop where
  one : 1 ≤ C
  signal : t.signal ≤ C*R
  temperature : S.tau ≤ 1
  flag : S.flags ≤ C
  rows : S.logQ ≤ C
  dimension : S.tau^2*S.logD ≤ C*(t.m+t.r)
  price : S.tau*S.budget ≤ 1 + 2*C*t.eta*Real.sqrt t.r*(1+t.h+t.m)

theorem price_of_slope {t : Scale} {C A D : ℝ} (hc : 0 ≤ C)
    (h : S.budget ≤ A + C*(1+t.h+t.m)*D) (ha : S.tau*A ≤ 1)
    (hd : S.tau*D ≤ 2*t.eta*Real.sqrt t.r) :
    S.tau*S.budget ≤ 1 + 2*C*t.eta*Real.sqrt t.r*(1+t.h+t.m) := by
  linarith only [mul_le_mul_of_nonneg_left h S.tau_pos.le,ha,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hc t.size_pos.le)]

variable {S} {t : Scale} {C R : ℝ}

theorem Fits.pos (h : S.Fits t C R) : 0 < R :=
  pos_of_mul_pos_right (t.signal_pos.trans_le h.signal) (zero_le_one.trans h.one)

theorem Fits.estimate (h : S.Fits t C R) :
    S.errorBound t.g / (t.delta*R) ≤ 6*C^2*t.rate := by
  have hc := zero_lt_one.trans_le h.one
  have ha := mul_le_mul h.temperature h.rows S.logQ_pos zero_le_one
  have hf := mul_le_mul_of_nonneg_left h.flag t.g_pos.le
  have hw : C ≤ C*t.g := by simpa only [mul_one] using mul_le_mul_of_nonneg_left t.g_one hc.le
  have hd : Real.log 2/(2*t.g) * S.tau^2*S.logD ≤ C*t.g := by
    have hl : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have ht := mul_le_mul hl h.dimension (mul_nonneg (sq_nonneg _) S.logD_pos) (by norm_num)
    rw [← t.g_sq] at ht
    have hg := t.g_pos
    field_simp
    linarith only [ht]
  let B := t.eta*Real.sqrt t.r*(1+t.h+t.m)
  have hb : 0 ≤ B := mul_nonneg (mul_nonneg t.eta_pos (Real.sqrt_nonneg _)) t.size_pos.le
  have he : S.errorBound t.g ≤ 6*C*(t.g+B) := by
    have hb' := mul_nonneg hc.le hb
    unfold errorBound B at *
    linarith only [h.price,h.one,hw,ha,hf,hd,hb']
  have hx := mul_le_mul_of_nonneg_left h.signal (show 0 ≤ 6*C*(t.g+B) from
    mul_nonneg (by positivity) (add_nonneg t.g_pos.le hb))
  have hs := t.signal_pos
  have hδ := t.delta_pos
  have hR := h.pos
  rw [t.rate_eq]
  change S.errorBound t.g / _ ≤ 6*C^2*((t.g+B)/_)
  field_simp
  linarith only [hx,mul_le_mul_of_nonneg_right he hs.le]

end Sectors
end
end ZilberPink.Thermal
