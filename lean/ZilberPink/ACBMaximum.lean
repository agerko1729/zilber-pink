import ZilberPink.NBGerm

/-!
# Boundary comparison across a puncture

A bounded-above function with the harmonic maximum property
on a punctured disk is bounded by its boundary values.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Metric Filter Set
open scoped Topology

variable {u : ℂ → ℝ} {x : ℂ}

theorem MaximumGerm.add_re (h : MaximumGerm u x) {b : ℂ → ℂ} (hb : AnalyticAt ℂ b x) :
    MaximumGerm (fun t => u t + (b t).re) x := by
  intro c hc hm
  simpa only [Pi.add_apply, Complex.add_re, add_assoc] using
    h (b + c) (hb.add hc) (by simpa only [Pi.add_apply, Complex.add_re, add_assoc] using hm)

private theorem boundary {R : ℝ} {F : ℂ → ℝ} (hR : 0 < R)
    (hc : ContinuousOn F (closedBall 0 R))
    (h₀ : F 0 = 0) (hx : x ∈ closedBall 0 R) (hp : 0 < F x)
    (hm : ∀ y ∈ ball 0 R, 0 < F y → IsLocalMax F y → ∀ᶠ z in 𝓝 y, F z = F y) :
    ∃ z : ℂ, ‖z‖ = R ∧ F x ≤ F z := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall 0 R).exists_isMaxOn ⟨x, hx⟩ hc
  have hpos : 0 < F z := hp.trans_le (hmax hx)
  refine ⟨z, ?_, hmax hx⟩
  by_contra hn
  have hlt : z ∈ ball 0 R := by
    simpa using lt_of_le_of_ne (show ‖z‖ ≤ R by simpa using hz) hn
  let P := fun t : ball (0 : ℂ) R => F t.val = F z
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    by_cases he : F t.val = F z
    · have hh : IsLocalMax F t.val := by
        filter_upwards [isOpen_ball.mem_nhds t.property] with y hy
        exact (hmax (ball_subset_closedBall hy)).trans_eq he.symm
      have hv := hm _ t.property (he.symm ▸ hpos) hh
      filter_upwards [(continuous_subtype_val.tendsto t).eventually hv] with u hu
      exact propext ⟨fun _ => he, fun _ => hu.trans he⟩
    have hfc := hc.continuousAt (Filter.mem_of_superset (isOpen_ball.mem_nhds t.property) ball_subset_closedBall)
    filter_upwards [(continuous_subtype_val.tendsto t).eventually (hfc.eventually_ne he)] with u hu
    exact propext ⟨fun h => (hu h).elim, fun h => (he h).elim⟩
  letI : PreconnectedSpace (ball (0 : ℂ) R) := Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  have h : P ⟨0, mem_ball_self hR⟩ := (hl.apply_eq_of_preconnectedSpace ⟨z, hlt⟩ ⟨0, mem_ball_self hR⟩) ▸ rfl
  exact hpos.ne (h₀.symm.trans h)

theorem le_on_puncturedDisk {R B m : ℝ} (hR : 0 < R)
    (hc : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → ContinuousAt u z ∧ MaximumGerm u z ∧ u z ≤ B)
    (hm : ∀ z : ℂ, ‖z‖ = R → u z ≤ m) (hx : x ≠ 0) (hxr : ‖x‖ ≤ R) : u x ≤ m := by
  by_contra! hl
  let A := R / ‖x‖ / (u x - m)
  have hp := norm_pos_iff.mpr hx
  have hA : 0 < A := div_pos (div_pos hR hp) (sub_pos.mpr hl)
  let F := fun z : ℂ => Real.exp (A * u z) * ‖z‖
  have h₀ : F 0 = 0 := by simp [F]
  have hF : ContinuousOn F (closedBall 0 R) := by
    intro z hz
    by_cases hn : z = 0
    · subst z
      have hd : ∀ᶠ y in 𝓝 (0 : ℂ), F y ≤ Real.exp (A*B) * ‖y‖ := by
        filter_upwards [closedBall_mem_nhds 0 hR] with y hy
        by_cases he : y = 0
        · simp [F, he]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hc y he (by simpa using hy)).2.2 hA.le)) (norm_nonneg _)
      have hv : ContinuousAt (fun y : ℂ => Real.exp (A*B) * ‖y‖) 0 := continuousAt_const.mul continuousAt_id.norm
      have hf : ContinuousAt F 0 := by
        rw [ContinuousAt, h₀]
        exact squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
          hd (by simpa only [norm_zero, mul_zero] using hv.tendsto)
      exact hf.continuousWithinAt
    exact ((Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
      (hc z hn (by simpa using hz)).1)).mul continuousAt_id.norm).continuousWithinAt
  have hm' : ∀ y ∈ ball 0 R, 0 < F y → IsLocalMax F y → ∀ᶠ z in 𝓝 y, F z = F y := by
    intro y hy hpos hmax
    have hn : y ≠ 0 := fun he => hpos.ne' (he ▸ h₀)
    exact (hc y hn (by simpa using ball_subset_closedBall hy)).2.1.weighted analyticAt_id hn hA hmax
  obtain ⟨z,hz,he⟩ := boundary hR hF h₀ (by simpa using hxr) (mul_pos (Real.exp_pos _) hp) hm'
  change Real.exp (A * u x) * ‖x‖ ≤ Real.exp (A * u z) * ‖z‖ at he
  rw [hz] at he
  have hu := he.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm z hz) hA.le)) hR.le)
  have ha : A * (u x - m) = R / ‖x‖ := div_mul_cancel₀ _ (sub_ne_zero.mpr hl.ne')
  have hd : R / ‖x‖ < Real.exp (A * (u x - m)) := by
    rw [ha]
    linarith only [Real.add_one_le_exp (R / ‖x‖)]
  have ht := mul_lt_mul_of_pos_left ((div_lt_iff₀ hp).mp hd) (Real.exp_pos (A * m))
  rw [← mul_assoc, ← Real.exp_add, show A * m + A * (u x - m) = A * u x by ring] at ht
  exact ht.not_ge hu

theorem puncturedRadius {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → P z := by
  obtain ⟨R,hR,hu⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨R/2, half_pos hR, fun z hn hz => hu (by simpa using hz.trans_lt (half_lt_self hR)) hn⟩

theorem eventually_le_negative
    (hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt u z ∧ MaximumGerm u z ∧ u z < 0) :
    ∃ m : ℝ, m < 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), u z ≤ m := by
  obtain ⟨R,hR,hu⟩ := puncturedRadius hc
  have ho (z : ℂ) (hz : z ∈ sphere 0 R) : ContinuousAt u z ∧ u z < 0 := by
    have he : ‖z‖ = R := by simpa using hz
    obtain ⟨ha,_,hb⟩ := hu z (norm_pos_iff.mp (he.symm ▸ hR)) he.le
    exact ⟨ha,hb⟩
  have he : (R : ℂ) ∈ sphere 0 R := by simp [abs_of_pos hR]
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere 0 R).exists_isMaxOn ⟨_, he⟩ fun z hz => (ho z hz).1.continuousWithinAt
  refine ⟨u v,(ho _ hv).2, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 hR), self_mem_nhdsWithin] with z hz hn
  exact le_on_puncturedDisk hR (fun y hy hr =>
    ⟨(hu _ hy hr).1,(hu _ hy hr).2.1,(hu _ hy hr).2.2.le⟩) (fun y hy => hm (by simpa using hy)) hn
    (by simpa using hz)

end ZilberPink.Coordinates.PuncturedLine
