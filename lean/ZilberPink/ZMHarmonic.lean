import ZilberPink.NBGerm

/-!
# Harmonic comparison on an upper half-plane

A harmonic function with a pole below the horizontal
test line supplies an inverse quadratic lower bound
for the magnitude of a strictly negative function.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Set Metric Filter
open scoped Topology

noncomputable section

variable {u : ℂ → ℝ}

theorem max_on_boundary {K : Set ℂ} {f : ℂ → ℝ} (hK : IsCompact K) (h₀ : 0 ∉ K)
    (hc : ContinuousOn f K) (hm : ∀ x ∈ K, IsLocalMax f x → ∀ᶠ z in 𝓝 x, f z = f x)
    {x : ℂ} (hx : x ∈ K) : ∃ y ∈ K, y ∉ interior K ∧ f x ≤ f y := by
  obtain ⟨w,hw,hmax⟩ := hK.exists_isMaxOn ⟨x,hx⟩ hc
  let S := K ∩ f ⁻¹' {f w}
  have hs : IsClosed S := hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  by_contra! hn
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy,he⟩
    change f y = f w at he
    have hi : y ∈ interior K := by
      by_contra ht
      exact (hn y hy ht).not_ge ((hmax hx).trans_eq he.symm)
    have hh := mem_interior_iff_mem_nhds.mp hi
    have hl : IsLocalMax f y := by
      filter_upwards [hh] with z hz
      exact (hmax hz).trans_eq he.symm
    filter_upwards [hh,hm y hy hl] with z hz he'
    exact ⟨hz,he'.trans he⟩
  have he := IsClopen.eq_univ ⟨hs,ho⟩ (show S.Nonempty from ⟨w,hw,rfl⟩)
  exact h₀ (show 0 ∈ S by rw [he]; trivial).1

private def pole : ℂ := ⟨0,1/2⟩

private def barrier (c : ℝ) (z : ℂ) := (c:ℂ) * Complex.I / (z - pole)

private theorem barrier_eq (c : ℝ) (z : ℂ) :
    (barrier c z).re = c * (z.im-1/2) / Complex.normSq (z-pole) := by
  simp [barrier,Complex.div_re,pole]

private theorem barrier_le {c : ℝ} (hc : 0 < c) (z : ℂ) : (barrier c z).re ≤ c / dist z pole := by
  refine (Complex.re_le_norm _).trans_eq ?_
  simp [barrier,dist_eq_norm,abs_of_pos hc]

private theorem barrier_halfplane (hc : ∀ z : ℂ, 0 < z.im → ContinuousAt u z)
    (hn : ∀ z : ℂ, 0 < z.im → u z < 0) (hm : ∀ z : ℂ, 0 < z.im → MaximumGerm u z) :
    ∃ c : ℝ, 0 < c ∧ (∃ w ∈ closedBall pole (1/4), c = -u w / 4) ∧
      ∀ z : ℂ, 1/2 ≤ z.im → 1/4 ≤ dist z pole → u z + (barrier c z).re ≤ 0 := by
  have him (z : ℂ) (hz : z ∈ closedBall pole (1/4)) : 0 < z.im := by
    have hh := Complex.im_le_norm (pole-z)
    rw [← dist_eq_norm,dist_comm pole z,Complex.sub_im] at hh
    change 1/2-z.im ≤ dist z pole at hh
    linarith [mem_closedBall.mp hz]
  obtain ⟨w,hw,hmax⟩ := (isCompact_closedBall pole (1/4)).exists_isMaxOn
    ⟨pole,mem_closedBall_self (by norm_num)⟩ (fun z hz => (hc z (him z hz)).continuousWithinAt)
  let c := -u w / 4
  have hp : 0 < c := div_pos (neg_pos.mpr (hn w (him w hw))) (by norm_num)
  refine ⟨c,hp,⟨w,hw,rfl⟩,fun z hz hz' => ?_⟩
  let f := fun z => u z + (barrier c z).re
  change f z ≤ 0
  by_contra! hf
  let R := max (dist z pole) (c / f z) + 1
  have hR : dist z pole < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hr : c / f z < R := (le_max_right _ _).trans_lt (lt_add_one _)
  let K := closedBall pole R ∩ {x : ℂ | 1/2 ≤ x.im} ∩ {x : ℂ | 1/4 ≤ dist x pole}
  have hK : IsCompact K := ((isCompact_closedBall pole R).inter_right
    (isClosed_le continuous_const Complex.continuous_im)).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have h₀ : 0 ∉ K := by intro h; have hh : (1:ℝ)/2 ≤ 0 := h.1.2; norm_num at hh
  have hpos (x : ℂ) (hx : x ∈ K) : 0 < x.im := (by norm_num : (0:ℝ) < 1/2).trans_le hx.1.2
  have hb (x : ℂ) (hx : x ∈ K) : AnalyticAt ℂ (barrier c) x := by
    have hh : 0 < dist x pole := (by norm_num : (0:ℝ) < 1/4).trans_le hx.2
    exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr (dist_pos.mp hh))
  have hcont : ContinuousOn f K := fun x hx =>
    ((hc x (hpos x hx)).add (Complex.continuous_re.continuousAt.comp (hb x hx).continuousAt)).continuousWithinAt
  obtain ⟨y,hy,hy',hval⟩ := max_on_boundary hK h₀ hcont (fun x hx => hm x (hpos x hx) _ (hb x hx))
    (show z ∈ K from ⟨⟨hR.le,hz⟩,hz'⟩)
  have hyu := hn y (hpos y hy)
  have hbar : f z < (barrier c y).re := hval.trans_lt (add_lt_of_neg_left _ hyu)
  have hu : dist y pole < R := by
    have hi := hbar.trans_le (barrier_le hp y)
    have hypos : 0 < dist y pole := (by norm_num : (0:ℝ) < 1/4).trans_le hy.2
    refine lt_trans ?_ hr
    exact (lt_div_iff₀ hf).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hypos).mp hi)
  have hs : 1/2 < y.im := lt_of_le_of_ne hy.1.2 fun he => by
    rw [barrier_eq,← he,sub_self,mul_zero,zero_div] at hbar
    exact hf.not_ge hbar.le
  have ht : 1/4 < dist y pole := lt_of_le_of_ne hy.2 fun he => by
    have hh : u y ≤ u w := hmax (show y ∈ closedBall pole (1/4) from he.ge)
    have ht' := barrier_le hp y
    rw [← he] at ht'
    change f z ≤ u y + (barrier c y).re at hval
    have hc' : c / (1/4) = -u w := by unfold c; ring
    linarith
  apply hy'
  apply mem_interior_iff_mem_nhds.mpr
  have hdist : ContinuousAt (fun x => dist x pole) y := (continuous_id.dist continuous_const).continuousAt
  filter_upwards [hdist.eventually_lt continuousAt_const hu,
    continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hs,
    continuousAt_const.eventually_lt hdist ht] with x hx hx' hx''
  exact ⟨⟨hx.le,hx'.le⟩,hx''.le⟩

/-- This smaller ball is compact and stays away from the real axis. -/
def anchorBall : Set ℂ := closedBall pole (1/4)

theorem anchorBall_compact : IsCompact anchorBall := isCompact_closedBall _ _

theorem anchorBall_upper {w : ℂ} (hw : w ∈ anchorBall) : 0 < w.im := by
  have h := Complex.im_le_norm (pole-w)
  rw [← dist_eq_norm,dist_comm pole w,Complex.sub_im] at h
  change 1/2-w.im ≤ dist w pole at h
  linarith [mem_closedBall.mp hw]

/-- Keep the value at an explicit interior point. This
allows the estimate to be iterated in several coordinates. -/
theorem bound_at_height (hc : ∀ z : ℂ, 0 < z.im → ContinuousAt u z)
    (hn : ∀ z : ℂ, 0 < z.im → u z < 0) (hm : ∀ z : ℂ, 0 < z.im → MaximumGerm u z)
    (z : ℂ) (hz : 1 ≤ z.im) :
    ∃ w ∈ anchorBall, -u w ≤ (-u z) * (8 * (1 + ‖z‖)^2) := by
  obtain ⟨c,hc',⟨w,hw,he⟩,hb⟩ := barrier_halfplane hc hn hm
  have hd : 1/4 ≤ dist z pole := by
    have ht := Complex.im_le_norm (z-pole)
    rw [Complex.sub_im,← dist_eq_norm] at ht
    change z.im-1/2 ≤ dist z pole at ht
    linarith
  have hh := hb z (by linarith) hd
  rw [barrier_eq] at hh
  have ht : 0 < Complex.normSq (z-pole) := Complex.normSq_pos.mpr
    (sub_ne_zero.mpr (dist_pos.mp (lt_of_lt_of_le (by norm_num) hd)))
  have hs : Complex.normSq (z-pole) ≤ (1 + ‖z‖)^2 := by
    have he := Complex.sq_norm z
    rw [Complex.normSq_apply] at he
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,pole,sub_zero]
    nlinarith only [he,hz,norm_nonneg z]
  have h := (div_le_iff₀ ht).mp (show c * (z.im-1/2) / Complex.normSq (z-pole) ≤ -u z by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hs (neg_nonneg.mpr (hn z (by linarith)).le)
  refine ⟨w,hw,?_⟩
  linarith only [h,h₁,he,mul_le_mul_of_nonneg_left hz hc'.le]

theorem bound_of_halfplane (hc : ∀ z : ℂ, 0 < z.im → ContinuousAt u z)
    (hn : ∀ z : ℂ, 0 < z.im → u z < 0) (hm : ∀ z : ℂ, 0 < z.im → MaximumGerm u z) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, u (Complex.I + (x:ℂ)) ≤ -(c / (1+|x|)^2) := by
  obtain ⟨c,hc',_,h⟩ := barrier_halfplane hc hn hm
  refine ⟨c/2,half_pos hc',fun x => ?_⟩
  let z := Complex.I + (x:ℂ)
  have hi : z.im = 1 := by simp [z]
  have hd : 1/4 ≤ dist z pole := by
    have hh := Complex.im_le_norm (z-pole)
    rw [Complex.sub_im,hi,← dist_eq_norm] at hh
    change 1-1/2 ≤ dist z pole at hh
    linarith
  have he := h z (by linarith) hd
  have hs : Complex.normSq (z-pole) = x^2+1/4 := by
    simp [Complex.normSq_apply,z,pole]
    ring
  rw [barrier_eq,hi,hs,show c*(1-1/2) = c/2 by ring] at he
  have hb : x^2+1/4 ≤ (1+|x|)^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have hh := div_le_div_of_nonneg_left (half_pos hc').le (by positivity : 0 < x^2+1/4) hb
  change u z ≤ _
  linarith

end
end ZilberPink.Coordinates.PuncturedLine
