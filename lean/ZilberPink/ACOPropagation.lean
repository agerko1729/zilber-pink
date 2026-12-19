import ZilberPink.ACOMaximum

/-!
# From high contact to global vanishing

A normalized modulus small at the center and at infinity would
attain a positive maximum on a compact annulus. Vanishing on the
omitted divisor keeps every positive maximum in the analytic family.
-/

namespace ZilberPink.Coordinates.Radial

open Filter Set Metric
open scoped Topology

variable {d k : ℕ} {S : Set (Vec d × ℂ)} {D H : Vec d × ℂ → ℂ}
    {a : Vec d}

theorem Family.vanishes (h : Family S D) (hk : k ≠ 0) (ha : ∀ u, AnalyticAt ℂ H u)
    (hd : ∀ u, D u = 0 → H u = 0)
    (h₀ : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 a, ∀ w, (y,w) ∈ S → ‖H (y,w)‖ ≤ ε * ‖y-a‖^k)
    (hinf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ u ∈ S, R < ‖u.1-a‖ → ‖H u‖ ≤ ε * ‖u.1-a‖^k) :
    ∀ u ∈ S, H u = 0 := by
  intro v hv
  by_contra hn
  let r := fun u : Vec d × ℂ => ‖u.1-a‖
  let f := fun u : Vec d × ℂ => ‖H u‖ / r u ^ k
  have hr : Continuous r := (continuous_fst.sub continuous_const).norm
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun u => (ha u).continuousAt
  have hcenter (u) (hu : u ∈ S) (hr₀ : r u = 0) : H u = 0 := by
    have he : u.1 = a := sub_eq_zero.mp (norm_eq_zero.mp hr₀)
    have hle := (h₀ 1 zero_lt_one).self_of_nhds u.2 (by rwa [← he])
    simpa [← he,zero_pow hk] using hle
  have hp : 0 < r v := lt_of_le_of_ne (norm_nonneg _) (fun e => hn (hcenter v hv e.symm))
  have hvf : 0 < f v := div_pos (norm_pos_iff.mpr hn) (pow_pos hp _)
  let ε := f v / 2
  have hε : 0 < ε := half_pos hvf
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp (h₀ ε hε)
  obtain ⟨R,hlarge⟩ := hinf ε hε
  obtain ⟨C,hC,hbound⟩ := h.bound
  let K := (closedBall a R ×ˢ closedBall (0 : ℂ) (C*(1+(R+‖a‖)))) ∩
    (closure S ∩ {u | δ ≤ r u})
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_closure.inter (isClosed_le continuous_const hr))
  have hKin (u) (hu : u ∈ S) (hg : ε * r u ^ k < ‖H u‖) : u ∈ K := by
    have h₁ : δ ≤ r u := by
      by_contra! hlt
      have hb : u.1 ∈ ball a δ := by simpa only [mem_ball,dist_eq_norm] using hlt
      exact hg.not_ge (hsmall hb _ hu)
    have h₂ : r u ≤ R := le_of_not_gt fun ht => hg.not_ge (hlarge u hu ht)
    have h₃ : ‖u.1‖ ≤ R+‖a‖ := by
      calc
        _ = ‖(u.1-a)+a‖ := by rw [sub_add_cancel]
        _ ≤ r u + ‖a‖ := norm_add_le _ _
        _ ≤ R+‖a‖ := add_le_add_left h₂ _
    exact ⟨⟨by simpa only [mem_closedBall,dist_eq_norm] using h₂,
      mem_closedBall_zero_iff.mpr ((hbound u hu).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right h₃ _) hC.le))⟩,subset_closure hu,h₁⟩
  have hpos (u) (hu : u ∈ K) : 0 < r u := hδ.trans_le hu.2.2
  have hcont : ContinuousOn f K := hH.norm.continuousOn.div (hr.pow k).continuousOn
    (fun u hu => (pow_pos (hpos u hu) _).ne')
  have heps : ε < f v := half_lt_self hvf
  have hvK : v ∈ K := hKin v hv ((lt_div_iff₀ (pow_pos hp _)).mp heps)
  obtain ⟨u,hu,hm⟩ := hK.exists_isMaxOn ⟨v,hvK⟩ hcont
  let c := f u
  have hc : ε < c := heps.trans_le (hm hvK)
  have hb (z) (hz : z ∈ S) : ‖H z‖ ≤ c * r z ^ k := by
    by_cases hg : ε * r z ^ k < ‖H z‖
    · have hz' := hKin z hz hg
      exact (div_le_iff₀ (pow_pos (hpos z hz') _)).mp (hm hz')
    exact (le_of_not_gt hg).trans (mul_le_mul_of_nonneg_right hc.le (pow_nonneg (norm_nonneg _) _))
  let T := K ∩ {z | ‖H z‖ = c * r z ^ k}
  have hT : IsCompact T := hK.inter_right (isClosed_eq hH.norm (continuous_const.mul (hr.pow _)))
  have huT : u ∈ T := ⟨hu,(div_mul_cancel₀ _ (pow_pos (hpos u hu) _).ne').symm⟩
  obtain ⟨w,hw,hwmax⟩ := hT.exists_isMaxOn ⟨u,huT⟩ hr.continuousOn
  have hwpos := hpos w hw.1
  have hwS : w ∈ S := by
    apply h.mem_of_closure hw.1.2.1
    intro he
    have hh : ‖H w‖ = c * r w ^ k := hw.2
    rw [hd w he,norm_zero] at hh
    exact (mul_pos (hε.trans hc) (pow_pos hwpos _)).ne hh
  refine h.no_farthest hwS (sub_ne_zero.mp (norm_pos_iff.mp hwpos)) (ha _) hb hw.2 ?_
  intro z hz he
  by_cases he' : 0 < r z
  · apply hwmax
    exact ⟨hKin z hz (he ▸ mul_lt_mul_of_pos_right hc (pow_pos he' _)),he⟩
  exact (le_of_not_gt he').trans hwpos.le

end ZilberPink.Coordinates.Radial
