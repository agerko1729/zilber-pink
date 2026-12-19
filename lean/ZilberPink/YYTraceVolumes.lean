import ZilberPink.YYVolumeDistance
import ZilberPink.YYMarkedGate

/-!
# The trace contradiction from separate rectangle bounds

The reference lower bound and the calibrated comparison upper bound
are geometric inputs on two possibly different sequences of laws.
The passage from mesh tests to a common distance and the differing
digit Shannon estimate do not require a prior limit for the entropy
or the ratio of digit counts.
-/

namespace ZilberPink.Trace
open Filter Topology Entropy Transport
noncomputable section

variable {I W D : Type*} [Group W] [Fintype D] [DecidableEq D] {l : Filter I}
  {X : Pointed W D ℤ_[2]} {Y : I → Pointed W D ℤ_[2]} {e : D} {a : W} {c : ℤ}
  {s t : I → ℕ} {r : I → ℝ} {M : ℕ → Mesh} {P Q : I → Segments}

/-- In signal units `C` includes the common spectator and rectangle
corrections. The amplitude choice in §2.2 simplifies the comparison
upper bound to the indicated multiple of the digit ratio. -/
theorem vanishing_ratio_of_volumeTests (hc : coefficient X e a = c)
    (hd : ∀ᶠ i in l, 1 ≤ s i ∧ s i ≤ t i ∧ coefficient (Y i) e a ≠ coefficient X e a ∧
      (coefficient (Y i) e a - coefficient X e a).valuation = t i)
    (hr : Tendsto r l atTop) (hm : Exhausts M) (h : VolumeAgreement l M P Q)
    (hP : ∀ b, SmallTails l fun i => (P i).endpoints b)
    (hQ : ∀ b, SmallTails l fun i => (Q i).endpoints b)
    (hp : SmallTails l fun i => (P i).midpoints)
    (hq : SmallTails l fun i => (Q i).midpoints)
    (C : I → ℝ)
    (hleft : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      2 * gateEntropy (markedGate (Y i) a (t i) (s i)) / r i ≤ (P i).midpoints.second - C i + ε)
    (hright : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      (Q i).midpoints.second - C i ≤ (s i : ℝ) / r i * Real.log 2 + ε) :
    Tendsto (fun i => (s i : ℝ) / r i) l (𝓝 0) := by
  have hs := (h.midpoints hm hP hQ).second hp hq
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : Tendsto (fun i => 2 * Real.log (|(c : ℝ)|+2) / r i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε * Real.log 2 / 4
  have hη : 0 < η := by positivity
  filter_upwards [hr.eventually (eventually_gt_atTop 0), hd, hleft η hη, hright η hη,
    hs.eventually (gt_mem_nhds hη), hsmall.eventually (gt_mem_nhds hη)]
    with i hi hdi h₁ h₂ h₃ h₄
  obtain ⟨hs',hst,hne,hval⟩ := hdi
  have hlo := markedGate_lower hc hs' hst hne hval
  have hx : 2 * ((s i : ℝ)/r i * Real.log 2) - 2 * Real.log (|(c : ℝ)|+2) / r i ≤
      2 * gateEntropy (markedGate (Y i) a (t i) (s i)) / r i := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc, ← sub_div, ← mul_sub]
    gcongr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : (0:ℝ) ≤ (s i : ℝ)/r i)]
  apply lt_of_mul_lt_mul_right _ hl.le
  dsimp only [η] at h₁ h₂ h₃ h₄
  linarith only [hx, h₁, h₂, h₃, h₄]

end
end ZilberPink.Trace
