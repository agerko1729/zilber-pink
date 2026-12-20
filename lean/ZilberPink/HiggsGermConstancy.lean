import ZilberPink.HiggsGermBoundary

/-!
# Constancy with subpower growth and logarithmic maximum tests

As in NBMaximum, invert around a point of low value.
The test function uses an arbitrarily large power of
the nonnegative function, allowing zeros in the interior.
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Set Metric Filter PuncturedLine
open scoped Topology
noncomputable section

variable {u : ℂ → ℝ} {D : Finset ℂ}

structure LogMaximum (D : Finset ℂ) (u : ℂ → ℝ) : Prop where
  continuous : ∀ x ∉ D, ContinuousAt u x
  nonneg : ∀ x ∉ D, 0 ≤ u x
  maximum : ∀ x ∉ D, 0 < u x → MaximumGerm (fun t => Real.log (u t)) x

variable (h : LogMaximum D u) (hs : Subpower D u)

include h hs in
private theorem weighted_boundary (a : ℂ) {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {x : ℂ} (hx : x ∈ closedBall 0 R) (hg : factor D a x ≠ 0) (hu : 0 < u (a+x⁻¹)) :
    ∃ z : ℂ, ‖z‖ = R ∧ factor D a z ≠ 0 ∧ u (a+x⁻¹)^n * ‖factor D a x‖ ≤ u (a+z⁻¹)^n * ‖factor D a z‖ := by
  let g := factor D a
  let f := fun t : ℂ => u (a+t⁻¹)
  let F := fun t : ℂ => f t ^ n * ‖g t‖
  have hc : Continuous F := hs.continuous h.continuous a n
  have h₀ : F 0 = 0 := by simp [F,g,factor]
  have hp : 0 < F x := mul_pos (pow_pos hu _) (norm_pos_iff.mpr hg)
  have hne (z) (hz : 0 < F z) : g z ≠ 0 := by
    intro he
    simp [F,he] at hz
  have hm (z) (hz : 0 < F z) (hmax : IsLocalMax F z) : ∀ᶠ t in 𝓝 z, F t = F z := by
    have hk := hne z hz
    obtain ⟨h₁,h₂⟩ := (factor_ne ..).mp hk
    have hpos : 0 < f z := lt_of_le_of_ne (h.nonneg _ h₂) (fun he => by
      change 0 = f z at he
      simp [F,← he,hn.ne'] at hz)
    have hf : ContinuousAt f z := (h.continuous _ h₂).comp (f := fun t : ℂ => a+t⁻¹) (continuousAt_const.add (continuousAt_inv₀ h₁))
    have he : ∀ᶠ t in 𝓝 z, Real.exp ((n:ℝ) * Real.log (f t)) * ‖g t‖ = F t := by
      filter_upwards [hf.eventually (lt_mem_nhds hpos)] with t ht
      rw [Real.exp_nat_mul,Real.exp_log ht]
    have hh : IsLocalMax (fun t => Real.exp ((n:ℝ) * Real.log (f t)) * ‖g t‖) z := by
      filter_upwards [he,hmax] with t ht hm
      rwa [ht,he.self_of_nhds]
    have hl := ((h.maximum _ h₂ hpos).inverse a h₁).weighted (analytic_factor D a z) hk (Nat.cast_pos.mpr hn) hh
    filter_upwards [he,hl] with t ht h
    exact ht.symm.trans (h.trans he.self_of_nhds)
  obtain ⟨z,hz,he⟩ := exists_boundary_max hR hc h₀ hx hp hm
  exact ⟨z,hz,hne z (hp.trans_le he),he⟩

private theorem dominates {K c b m : ℝ} (hK : 0 < K) (hc : 0 < c) (hm : 0 ≤ m) (he : m < b) :
    ∃ n : ℕ, 0 < n ∧ m^n * K < b^n * c := by
  have hb := hm.trans_lt he
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hm hb.le) ((div_lt_one hb).mpr he)
  obtain ⟨n,hn,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and (h.eventually (gt_mem_nhds (div_pos hc hK)))).exists
  rw [div_pow,div_lt_div_iff₀ (pow_pos hb n) hK,mul_comm c] at ht
  exact ⟨n,hn,ht⟩

include h hs in
private theorem value_le {x a : ℂ} (hx : x ∉ D) (ha : a ∉ D) : u x ≤ u a := by
  by_contra! hlt
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hlt
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp ((h.continuous a ha).eventually_lt continuousAt_const hm₁)
  let w := (x - a)⁻¹
  have hw : w ≠ 0 := inv_ne_zero (sub_ne_zero.mpr fun he => hlt.ne' (congrArg u he))
  have heq : a + w⁻¹ = x := by simp [w]
  have hn : factor D a w ≠ 0 := (factor_ne D a w).mpr ⟨hw, heq.symm ▸ hx⟩
  obtain ⟨R, h₁, h₂⟩ : ∃ R : ℝ, ‖w‖ < R ∧ δ⁻¹ < R :=
    ⟨max ‖w‖ δ⁻¹ + 1, (le_max_left ..).trans_lt (lt_add_one _), (le_max_right ..).trans_lt (lt_add_one _)⟩
  have hR : 0 < R := (norm_nonneg _).trans_lt h₁
  have hw' : w ∈ closedBall 0 R := by simpa using h₁.le
  have hcont : Continuous (fun z => ‖factor D a z‖) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_factor D a z).continuousAt.norm
  obtain ⟨t, _, ht⟩ := (isCompact_closedBall 0 R).exists_isMaxOn ⟨w, hw'⟩ hcont.continuousOn
  have hK : 0 < ‖factor D a t‖ := (norm_pos_iff.mpr hn).trans_le (ht hw')
  obtain ⟨n, hN, hd⟩ := dominates hK (norm_pos_iff.mpr hn) ((h.nonneg a ha).trans hm₁.le) hm₂
  have hp : 0 < u (a+w⁻¹) := heq.symm ▸ (h.nonneg a ha).trans_lt hlt
  obtain ⟨z, hz, hg, hmax⟩ := weighted_boundary h hs a hN hR hw' hn hp
  have hu : u (a+z⁻¹) < m := by
    apply hnear
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_inv,hz]
    exact (inv_lt_comm₀ hR hδ).mpr h₂
  have hz' : z ∈ closedBall 0 R := by simpa using hz.le
  have hnu := h.nonneg _ ((factor_ne ..).mp hg).2
  have hbound := mul_le_mul (pow_le_pow_left₀ hnu hu.le n) (ht hz') (norm_nonneg _) (pow_nonneg (hnu.trans hu.le) _)
  rw [heq] at hmax
  exact hd.not_ge (hmax.trans hbound)

include h hs in
theorem LogMaximum.constant {x y : ℂ} (hx : x ∉ D) (hy : y ∉ D) : u x = u y :=
  le_antisymm (value_le h hs hx hy) (value_le h hs hy hx)

end
end ZilberPink.Coordinates.HiggsGerm
