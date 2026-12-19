import ZilberPink.ACOLocal

/-!
# A maximum principle along radial sections

If an entire function on the vertical family is controlled by a
power of the distance to a parameter, equality cannot have a
farthest point at positive distance. On the line through the two
parameters the norm bound becomes a scalar maximum principle.
-/

namespace ZilberPink.Coordinates.Radial

open ComplexGerms Filter Set
open scoped Topology

variable {d j : ℕ} {S : Set (Vec d × ℂ)} {D H : Vec d × ℂ → ℂ}
    {a : Vec d} {c : ℝ}

private theorem norm_not_near (w : ℂ) : {v : ℂ | ‖v‖ ≤ ‖w‖} ∉ 𝓝 w := by
  intro h
  have hh : Metric.closedBall 0 ‖w‖ ∈ 𝓝 w := mem_of_superset h fun _ h => mem_closedBall_zero_iff.mpr h
  have hi := mem_interior_iff_mem_nhds.mpr hh
  rw [interior_closedBall'] at hi
  exact lt_irrefl _ (mem_ball_zero_iff.mp hi)

theorem Family.no_farthest (h : Family S D) {u : Vec d × ℂ}
    (hu : u ∈ S) (hn : u.1 ≠ a) (ha : AnalyticAt ℂ H u)
    (hb : ∀ v ∈ S, ‖H v‖ ≤ c * ‖v.1-a‖^j)
    (he : ‖H u‖ = c * ‖u.1-a‖^j)
    (hm : ∀ v ∈ S, ‖H v‖ = c * ‖v.1-a‖^j → ‖v.1-a‖ ≤ ‖u.1-a‖) : False := by
  let L := fun t : ℂ => a + t • (u.1-a)
  let g := fun q : ℂ × ℂ => (L q.1,q.2)
  let b := ((1 : ℂ),u.2)
  let f := fun q : ℂ × ℂ => H (g q) / q.1^j
  have hL : AnalyticAt ℂ L 1 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h₁ : L 1 = u.1 := by simp [L]
  have hg : AnalyticAt ℂ g b := (hL.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have hgu : g b = u := by simp [g,b,h₁]
  have hf : AnalyticAt ℂ f b := (ha.comp_of_eq hg hgu).div (analyticAt_fst.pow j) (by simp [b])
  have hfu : f b = H u := by simp [f,hgu,b]
  have hnorm (q : ℂ × ℂ) : ‖(g q).1-a‖ = ‖q.1‖ * ‖u.1-a‖ := by
    simp [g,L,norm_smul]
  have hm' (q : ℂ × ℂ) : c * ‖(g q).1-a‖^j = ‖f b‖ * ‖q.1‖^j := by
    rw [hnorm,mul_pow,hfu,he]
    ring
  have hne : ∀ᶠ q in 𝓝 b, q.1 ≠ 0 := continuousAt_fst.eventually_ne one_ne_zero
  have hle : ∀ᶠ q in 𝓝 b, q ∈ g ⁻¹' S → ‖f q‖ ≤ ‖f b‖ := by
    filter_upwards [hne] with q hq hs
    rw [show ‖f q‖ = ‖H (g q)‖ / ‖q.1‖^j by simp [f]]
    exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hq) _)).mpr ((hb _ hs).trans_eq (hm' q))
  have hs := h.equation u (h.avoids u hu)
  have hc := (hs.zeros.preimage hg hgu).eventually_eq_of_omitted hf (norm_not_near (f b)) hle
  have hh : ∀ᶠ q in 𝓝 b, g q ∈ S → ‖q.1‖ ≤ 1 := by
    filter_upwards [hne,hc] with q hq hc hs'
    have hv : ‖H (g q)‖ = c * ‖(g q).1-a‖^j := by
      rw [hm',← hc hs']
      simp [f,hq]
    have h' := hm (g q) hs' hv
    rw [hnorm] at h'
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).mp
      (by simpa only [one_mul] using h')
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hh
  have ht : Tendsto L (𝓝 1) (𝓝 u.1) := by simpa only [h₁] using hL.continuousAt.tendsto
  have hp : ∀ᶠ q in 𝓝 u, q.2 ∈ W := (continuous_snd.tendsto u).eventually hW
  apply norm_not_near 1
  filter_upwards [hU,ht.eventually (hs.persists hu (h.finite _) hp)] with t ht' hw
  obtain ⟨w,hw,hw'⟩ := hw
  have hh := hUW (show (t,w) ∈ U ×ˢ W from ⟨ht',hw'⟩) hw
  simpa using hh

end ZilberPink.Coordinates.Radial
