import ZilberPink.TowerGrowthHeights

/-! # Vertical lines relating two consecutive heights -/

namespace ZilberPink.Coordinates.JointCusp.Tower

open Matrix Set

variable {k d : ℕ} {y : Index k → ℝ} {I : Index k} {T : List (Index k)} {b R : ℝ} {z : Vec k}

structure InStrip (z : Vec k) (y : Index k → ℝ) (T : List (Index k)) (R : ℝ) : Prop where
  heights : ∀ i, (z i).im = height y T i
  width : ∀ i, |(z i).re| ≤ R

theorem InStrip.inside (h : InStrip z y T R) (hy : admissible y b T) (hb : 0 < b)
    {u : Vec d} (hu : ‖u‖ ≤ 1/2) : (z,u) ∈ region k d :=
  ⟨fun i => (hb.trans_le (height_ge hy i)).trans_eq (h.heights i).symm,mem_ball_zero_iff.mpr (hu.trans_lt (by norm_num))⟩

theorem pairwise (h : T.Pairwise (· ⊆ ·)) : (T ++ [Finset.univ]).Pairwise (· ⊆ ·) := by
  rw [List.pairwise_append]
  exact ⟨h,by simp,by simp⟩

theorem first_mem (T : List (Index k)) : first T ∈ T ++ [Finset.univ] := by cases T <;> simp [first]

theorem InStrip.lower (hz : InStrip z y (I::T) R) (hi : I ⊆ first T) (hy : admissible y b (I::T)) (hb : 0 < b) :
    ∃ u : Vec k, (∀ i, if i ∈ I then 0 ≤ (u i).im else 0 < (u i).im) ∧
      rayAt I u ((y I:ℂ)*Complex.I) = z ∧
      ∀ x : ℂ, x.im = y (first T) → |x.re| ≤ 1 → InStrip (rayAt I u x) y T (R+1) := by
  let u := fun i => if i ∈ I then ((z i).re:ℂ) else z i
  have ht (i) : 0 < (z i).im := (hb.trans_le (height_ge hy _)).trans_eq (hz.heights i).symm
  refine ⟨u,fun i => ?_,?_,?_⟩
  · by_cases h : i ∈ I <;> simp [u,h,ht i]
  · funext i
    by_cases h : i ∈ I
    · have hh : (z i).im = y I := (hz.heights i).trans (if_pos h)
      rw [rayAt_apply,if_pos h,show u i = _ from if_pos h,← hh,Complex.re_add_im]
    simp [rayAt_apply,u,h]
  intro x hx hk
  refine ⟨fun i => ?_,fun i => ?_⟩
  · by_cases h : i ∈ I
    · simp [rayAt_apply,u,h,hx,height_first i (hi h)]
    simpa [rayAt_apply,u,h,height] using hz.heights i
  by_cases h : i ∈ I
  · rw [rayAt_apply,if_pos h,show u i = _ from if_pos h,Complex.add_re,Complex.ofReal_re]
    exact (abs_add_le ..).trans (add_le_add (hz.width i) hk)
  simpa only [rayAt_apply,u,if_neg h] using (hz.width i).trans (lt_add_one R).le

end ZilberPink.Coordinates.JointCusp.Tower
