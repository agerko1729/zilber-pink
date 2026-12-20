import ZilberPink.MeridianOrbitSlide

/-! The Alexander isotopy of a plane homeomorphism supported in a bounded disk. -/

namespace ZilberPink.CharacterSlide

open Set Filter Function unitInterval
open scoped Topology
noncomputable section

variable (e : ℂ ≃ₜ ℂ)

def shrink (u : I × ℂ) : ℂ :=
  u.2 + (u.1.val : ℂ) * (e (u.2 / (u.1.val : ℂ)) - u.2 / (u.1.val : ℂ))

@[simp] theorem shrink_zero (z : ℂ) : shrink e (0,z) = z := by simp [shrink]
@[simp] theorem shrink_one (z : ℂ) : shrink e (1,z) = e z := by simp [shrink]

theorem shrink_injective (t : I) : Injective (fun z => shrink e (t,z)) := by
  by_cases h : (t.val:ℂ) = 0
  · simpa only [shrink,h,zero_mul,add_zero] using (injective_id : Injective (id : ℂ → ℂ))
  have he (z) : shrink e (t,z) = (t.val:ℂ) * e (z / (t.val:ℂ)) := by
    simp only [shrink,mul_sub,mul_div_cancel₀ _ h]
    abel
  intro x y hxy
  simp only [he] at hxy
  exact (div_left_inj' h).mp (e.injective (mul_left_cancel₀ h hxy))

theorem continuous_shrink (he : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → e z = z) : Continuous (shrink e) := by
  obtain ⟨R,hR⟩ := he
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℂ) R).image
    (show Continuous (fun z => ‖e z - z‖) from (e.continuous.sub continuous_id).norm)).bddAbove
  have hb (z : ℂ) : ‖e z - z‖ ≤ max M 0 := by
    by_cases hz : R < ‖z‖
    · rw [hR z hz,sub_self,norm_zero]
      exact le_max_right _ _
    exact (hM (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (le_of_not_gt hz)))).trans (le_max_left _ _)
  let a := fun u : I × ℂ => (u.1.val:ℂ)
  have ha : Continuous a := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  apply continuous_iff_continuousAt.mpr
  intro u
  apply continuous_snd.continuousAt.add
  change ContinuousAt (fun t => a t * (e (t.2 / a t) - t.2 / a t)) u
  by_cases hu : a u = 0
  · change Tendsto _ (𝓝 u) (𝓝 (a u * _))
    rw [hu,zero_mul]
    have h : Tendsto (fun t => ‖a t‖ * max M 0) (𝓝 u) (𝓝 0) := by
      simpa only [hu,norm_zero,zero_mul] using (ha.norm.tendsto u).mul_const (max M 0)
    refine squeeze_zero_norm (fun t => ?_) h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hd := continuous_snd.continuousAt.div ha.continuousAt hu
  exact ha.continuousAt.mul ((e.continuous.continuousAt.comp hd).sub hd)

theorem exists_isotopy (he : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → e z = z) (w : ℂ) (hw : e w = w) :
    ∃ F : C(I × ℂ,ℂ), (∀ z, F (0,z) = z) ∧ (∀ z, F (1,z) = e z) ∧
      (∀ t, F (t,w) = w) ∧ ∀ t, Injective (fun z => F (t,z)) := by
  let f := (Homeomorph.addRight w).trans (e.trans (Homeomorph.addRight (-w)))
  have h₀ : f 0 = 0 := by change e (0+w) + -w = 0; simp [hw]
  obtain ⟨R,hR⟩ := he
  have hb : ∀ z : ℂ, R + ‖w‖ < ‖z‖ → f z = z := by
    intro z hz
    have h := norm_sub_le (z+w) w
    rw [add_sub_cancel_right] at h
    change e (z+w) + -w = z
    rw [hR _ (by linarith only [h,hz])]
    abel
  let F : C(I × ℂ,ℂ) := ⟨fun p => shrink f (p.1,p.2-w) + w,
    ((continuous_shrink f ⟨_,hb⟩).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add
      continuous_const⟩
  refine ⟨F,fun z => ?_,fun z => ?_,fun t => ?_,fun t x y h => ?_⟩
  · change shrink f (0,z-w) + w = z
    rw [shrink_zero,sub_add_cancel]
  · change shrink f (1,z-w) + w = e z
    rw [shrink_one]
    change e (z-w+w) + -w + w = e z
    simp
  · change shrink f (t,w-w) + w = w
    simp [shrink,h₀]
  change shrink f (t,x-w) + w = shrink f (t,y-w) + w at h
  exact sub_left_inj.mp (shrink_injective f t (add_right_cancel h))

end
end ZilberPink.CharacterSlide
