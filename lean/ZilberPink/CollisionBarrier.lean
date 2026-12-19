import ZilberPink.ACHWeightedTest

/-!
# A scalar maximum principle for moving punctures

The boundary argument of `ACHZeroBound` is applied
after absorbing the punctures in a holomorphic factor.
-/

namespace ZilberPink.Coordinates.WeightedDisk

open Set Filter Metric
open scoped Topology

noncomputable section

variable {q : ℂ → ℝ} {R : ℝ} {x : ℂ}

private theorem boundary (hc : ContinuousOn q (closedBall 0 R))
    (h₀ : q 0 = 0) (hx : ‖x‖ ≤ R) (hp : 0 < q x)
    (hm : ∀ y, ‖y‖ < R → 0 < q y → IsLocalMax q y → ∀ᶠ z in 𝓝 y, q z = q y) :
    ∃ y : ℂ, ‖y‖ = R ∧ q x ≤ q y := by
  have hx' : x ∈ closedBall 0 R := by simpa using hx
  obtain ⟨w,hw,hmax⟩ := (isCompact_closedBall 0 R).exists_isMaxOn ⟨x,hx'⟩ hc
  have hpos := hp.trans_le (hmax hx')
  let S := closedBall 0 R ∩ q ⁻¹' {q w}
  have hs : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  by_contra! hn
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy,he⟩
    change q y = q w at he
    have hi : ‖y‖ < R := lt_of_le_of_ne (by simpa using hy) fun hy' =>
      (hn y hy').not_ge ((hmax hx').trans_eq he.symm)
    have hh : ball (0:ℂ) R ∈ 𝓝 y := isOpen_ball.mem_nhds (by simpa using hi)
    have hl : IsLocalMax q y := by
      filter_upwards [hh] with z hz
      exact (hmax (ball_subset_closedBall hz)).trans_eq he.symm
    filter_upwards [hh,hm y hi (he.symm ▸ hpos) hl] with z hz he'
    exact ⟨ball_subset_closedBall hz,he'.trans he⟩
  have he := IsClopen.eq_univ ⟨hs,ho⟩ (show S.Nonempty from ⟨w,hw,rfl⟩)
  have hz : q 0 = q w := (show 0 ∈ S by rw [he]; trivial).2
  exact hpos.ne (h₀.symm.trans hz)

theorem collision_bound {g : ℂ → ℂ} {m : ℕ} (hm : 0 < m)
    (hg : ∀ t, ‖t‖ ≤ R → AnalyticAt ℂ g t)
    (hc : ∀ t, ‖t‖ ≤ R → ContinuousAt (fun u => q u ^ m * ‖g u‖) t)
    (h : ∀ t, ‖t‖ ≤ R → g t ≠ 0 → Test (fun u => q u ^ m) t)
    (hh : Test q 0) (h₀ : q 0 = 0) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t, ‖t‖ = R → q t ^ m * ‖g t‖ ≤ C * R^m) (hx : ‖x‖ ≤ R) :
    q x ^ m * ‖g x‖ ≤ C * ‖x‖^m := by
  by_cases hx' : x = 0
  · simp [hx',h₀,hm.ne']
  have hxpos := norm_pos_iff.mpr hx'
  have hR := hxpos.trans_le hx
  let f := fun t => q t ^ m * ‖g t‖ / ‖t‖^m
  have hf : ContinuousOn f (closedBall 0 R) := by
    intro t ht
    have ht' : ‖t‖ ≤ R := by simpa using ht
    by_cases htz : t = 0
    · subst t
      have hv : ContinuousAt (fun u => q u / ‖u‖) 0 := by simpa only [sub_zero] using hh.divide h₀
      have he : f = fun t => (q t / ‖t‖)^m * ‖g t‖ := by ext;unfold f;rw [div_pow,div_mul_eq_mul_div]
      rw [he]
      exact ((hv.pow m).mul (hg _ ht').continuousAt.norm).continuousWithinAt
    exact ((hc t ht').div (continuousAt_id.norm.pow _) (pow_ne_zero m (norm_ne_zero_iff.mpr htz))).continuousWithinAt
  apply (div_le_iff₀ (pow_pos hxpos m)).mp
  change f x ≤ C
  rcases le_or_gt (f x) 0 with he|he
  · exact he.trans hC
  have h₀' : f 0 = 0 := by simp [f,hm.ne']
  have hmax : ∀ y, ‖y‖ < R → 0 < f y → IsLocalMax f y → ∀ᶠ t in 𝓝 y, f t = f y := by
    intro y hy hp hh
    have hy' : y ≠ 0 := by rintro rfl;rw [h₀'] at hp;exact hp.false
    have hgy : g y ≠ 0 := by intro hn;simp [f,hn] at hp
    have he : f = fun t => q t ^ m * ‖g t / t^m‖ := by ext;unfold f;rw [norm_div,norm_pow,mul_div_assoc]
    rw [he] at hh ⊢
    exact (h y hy.le hgy).max _ ((hg _ hy.le).div (analyticAt_id.pow m) (pow_ne_zero m hy')) hh
  obtain ⟨y,hy,he⟩ := boundary hf h₀' hx he hmax
  refine he.trans ?_
  unfold f
  rw [hy,div_le_iff₀ (pow_pos hR m)]
  exact hb y hy

end
end ZilberPink.Coordinates.WeightedDisk
