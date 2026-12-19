import ZilberPink.GateTangentScore

/-!
# The vanishing-width estimate with only one digit reading
-/

namespace ZilberPink.Trace

open Function Set Filter
open scoped Topology
noncomputable section


open Entropy
variable {I W D : Type} [Group W] [Fintype D] [DecidableEq D] {a : W}
  {X : Pointed W D ℤ_[2]} {e : D} {c : ℤ} {Y : I → Pointed W D ℤ_[2]} {s t : I → ℕ}
  {r : I → ℝ} {l : Filter I} (B : ∀ i, DigitMeasurement D e (t i) (s i))

theorem vanishing_ratio_of_readings (hc : coefficient X e a = c)
    (hd : ∀ᶠ i in l, 1 ≤ s i ∧ s i ≤ t i ∧ coefficient (Y i) e a ≠ coefficient X e a ∧
      (coefficient (Y i) e a - coefficient X e a).valuation = t i)
    (hr : Tendsto r l atTop) (hB : RectangleBounds l r s (fun i => (B i).score (Y i) a)) :
    Tendsto (fun i => (s i : ℝ)/r i) l (𝓝 0) := by
  obtain ⟨M,P,Q,C,hm,h,hP,hQ,hp,hq,hl,hu⟩ := hB
  have hs := (h.midpoints hm hP hQ).second hp hq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L := 24*Real.log (c.natAbs+1 : ℕ)
  have hsmall : Tendsto (fun i => L / r i) l (𝓝 0) := tendsto_const_nhds.div_atTop hr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε * Real.log 2 / 8
  have hη : 0 < η := by positivity
  filter_upwards [hr.eventually (eventually_gt_atTop 0),hd,hl η hη,hu η hη,
    hs.eventually (gt_mem_nhds hη),hsmall.eventually (gt_mem_nhds hη)]
    with i hi hdi h₁ h₂ h₃ h₄
  obtain ⟨hs',hst,hne,hval⟩ := hdi
  have hh := (B i).lower hc hs' hst hne hval
  have hx : (3/2:ℝ)*((s i : ℝ)/r i * Real.log 2) - L/r i ≤ 2*(B i).score (Y i) a / r i := by
    calc
      _ = ((3/2:ℝ)*(s i : ℝ)*Real.log 2 - L)/r i := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hh hi.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity : (0:ℝ) ≤ (s i : ℝ)/r i)]
  apply lt_of_mul_lt_mul_right _ hlog.le
  dsimp only [η] at h₁ h₂ h₃ h₄
  linarith only [hx,h₁,h₂,h₃,h₄]

end
end ZilberPink.Trace
