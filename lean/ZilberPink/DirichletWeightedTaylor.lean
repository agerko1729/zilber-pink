import ZilberPink.DirichletWeightedOperator

/-!
# A uniform cubic remainder for the symmetric step
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Set Filter
open scoped Topology ContDiff
noncomputable section

theorem cubic_bound {f g h : ℝ → ℝ} {x C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc 0 x, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc 0 x, HasDerivAt g (h s) s)
    (hh : ∀ s ∈ Icc 0 x, |h s - h 0| ≤ C*x) :
    |f x - f 0 - x*g 0 - x^2/2*h 0| ≤ C*x^3 := by
  let G := fun s => g s - g 0 - s*h 0
  have hG (s : ℝ) (hs : s ∈ Icc 0 x) : HasDerivAt G (h s - h 0) s := by
    simpa only [one_mul] using ((hg s hs).sub_const (g 0)).sub ((hasDerivAt_id' s).mul_const (h 0))
  have hB (s : ℝ) (hs : s ∈ Icc 0 x) : ‖G s‖ ≤ C*x*x := by
    have he := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hG t ht).hasDerivWithinAt) hh (left_mem_Icc.mpr hx) hs
    rw [show G 0 = 0 by simp [G],sub_zero,sub_zero,Real.norm_of_nonneg hs.1] at he
    exact he.trans (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hC hx))
  let F := fun s => f s - f 0 - s*g 0 - s^2/2*h 0
  have hF (s : ℝ) (hs : s ∈ Icc 0 x) : HasDerivAt F (G s) s := by
    have he := (((hf s hs).sub_const (f 0)).sub ((hasDerivAt_id' s).mul_const (g 0))).sub
      ((((hasDerivAt_id' s).pow 2).div_const 2).mul_const (h 0))
    convert he using 1
    unfold G
    ring
  have he := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hF t ht).hasDerivWithinAt) hB (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
  rw [show F 0 = 0 by simp [F],sub_zero,sub_zero,Real.norm_of_nonneg hx] at he
  exact he.trans_eq (by ring)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem along {f : E → F} (z v : E) (s : ℝ) (h : DifferentiableAt ℝ f (z+s • v)) :
    HasDerivAt (fun a : ℝ => f (z+a • v)) (D v f (z+s • v)) s := by
  have he : HasDerivAt (fun a : ℝ => z+a • v) v s := by
    simpa only [one_smul] using ((hasDerivAt_id s).smul_const v).const_add z
  exact h.hasFDerivAt.comp_hasDerivAt s he

theorem along_time {f : ℝ × E → F} (z : E) (s : ℝ) (h : DifferentiableAt ℝ f (s,z)) :
    HasDerivAt (fun a => f (a,z)) (D (1,0) f (s,z)) s :=
  h.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s z))

theorem time_bound {f : ℝ × E → ℝ} {z : E} {x C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc 0 x, Smooth f (s,z))
    (hb : ∀ s ∈ Icc 0 x, |D (1,0) (D (1,0) (D (1,0) f)) (s,z)| ≤ C) :
    |f (x,z) - f (0,z) - x*D (1,0) f (0,z) - x^2/2*D (1,0) (D (1,0) f) (0,z)| ≤ C*x^3 := by
  apply cubic_bound (f := fun a => f (a,z)) (g := fun a => D (1,0) f (a,z))
    (h := fun a => D (1,0) (D (1,0) f) (a,z)) hx hC (fun s hs => along_time z s (hf s hs).diff)
    (fun s hs => along_time z s ((hf s hs).D _).diff)
  intro s hs
  have hd (a : ℝ) (ha : a ∈ Icc 0 x) := along_time z a (((hf a ha).D (1,0)).D (1,0)).diff
  have he := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hd a ha).hasDerivWithinAt) hb (left_mem_Icc.mpr hx) hs
  rw [sub_zero,Real.norm_of_nonneg hs.1] at he
  exact he.trans (mul_le_mul_of_nonneg_left hs.2 hC)

theorem uniform_time_bound {f : ℝ × E → ℝ} {K : Set E} (hk : IsCompact K) (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ K,
      |f (x,z) - f (0,z) - x*D (1,0) f (0,z) - x^2/2*D (1,0) (D (1,0) f) (0,z)| ≤ C*x^3 := by
  have he (a : ℝ × E) : Smooth f a := .of_forall fun _ => hf.contDiffAt
  have hh : Continuous (D (1,0) (D (1,0) (D (1,0) f))) :=
    continuous_iff_continuousAt.mpr fun a => ((((he a).D _).D _).D _).at.continuousAt
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hk).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x hx z hz => time_bound hx.1 (le_max_right _ _) (fun _ _ => he _) ?_⟩
  exact fun s hs => (hB (s,z) ⟨⟨hs.1,hs.2.trans hx.2⟩,hz⟩).trans (le_max_left _ _)

end
end ZilberPink.Energy.Dirichlet.Weighted
