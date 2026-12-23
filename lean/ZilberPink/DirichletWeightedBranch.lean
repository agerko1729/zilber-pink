import ZilberPink.DirichletWeightedOperator

/-!
# A translated trial with a quadratic weight
-/

/-!
## A uniform cubic remainder for the symmetric step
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

/-! ## Derivatives of the translated trial -/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E}

def branch (A B : ℝ) (v : E) (f : E → F) (p : ℝ × E) :=
  (1 + A*p.1 + B*p.1^2) • f (p.2 + p.1 • v)

theorem smooth_branch (h : Smooth f z) (A B : ℝ) (v : E) : Smooth (branch A B v f) (0,z) := by
  have he : ContDiff ℝ ∞ (fun p : ℝ × E => p.2 + p.1 • v) := by fun_prop
  have ht := he.continuous.tendsto (0,z)
  simp only [zero_smul,add_zero] at ht
  filter_upwards [ht.eventually h] with p hp
  exact (show ContDiffAt ℝ ∞ (fun p : ℝ × E => 1 + A*p.1 + B*p.1^2) p by fun_prop).smul
    (hp.comp p he.contDiffAt)

private theorem coeff_deriv (A B s : ℝ) :
    HasDerivAt (fun x => 1 + A*x + B*x^2) (A+2*B*s) s := by
  have he := (((hasDerivAt_id' s).const_mul A).const_add 1).add (((hasDerivAt_id' s).pow 2).const_mul B)
  convert he using 1
  ring

theorem branch_deriv (h : Smooth f z) (A B : ℝ) (v : E) :
    D (1,0) (branch A B v f) (0,z) = D v f z + A • f z ∧
    D (1,0) (D (1,0) (branch A B v f)) (0,z) =
      D v (D v f) z + (2*A) • D v f z + (2*B) • f z := by
  let b := branch A B v f
  have hb := smooth_branch h A B v
  have he : Tendsto (fun s : ℝ => z+s • v) (𝓝 0) (𝓝 z) := by
    simpa only [zero_smul,add_zero] using
      (show Continuous (fun s : ℝ => z+s • v) by fun_prop).tendsto 0
  let g := fun s : ℝ => (1+A*s+B*s^2) • D v f (z+s • v) + (A+2*B*s) • f (z+s • v)
  have hg : (fun s : ℝ => D (1,0) b (s,z)) =ᶠ[𝓝 0] g := by
    have ht : Tendsto (fun s : ℝ => (s,z)) (𝓝 0) (𝓝 (0,z)) := tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hb.near,he.eventually h.near] with s hs hv
    exact (along_time z s hs.diff).unique ((coeff_deriv A B s).smul (along z v s hv.diff))
  refine ⟨?_,?_⟩
  · simpa only [g,mul_zero,add_zero,zero_pow two_ne_zero,one_smul,zero_smul] using hg.eq_of_nhds
  have h0 : z+(0:ℝ) • v = z := by simp
  have h1 := along z v 0 (h0.symm ▸ h.diff)
  have h2 := along z v 0 (h0.symm ▸ (h.D v).diff)
  have hd := ((coeff_deriv A B 0).smul h2).add ((((hasDerivAt_id' 0).const_mul (2*B)).const_add A).smul h1)
  have hi := (along_time z 0 (hb.D (1,0)).diff).unique (hd.congr_of_eventuallyEq hg)
  rw [hi]
  simp only [mul_zero,mul_one,add_zero,zero_pow two_ne_zero,one_smul,zero_smul]
  module

theorem D_neg_dir (v : E) : D (-v) f = - D v f := funext fun _ => map_neg _ _

theorem DD_neg_dir (v : E) : D (-v) (D (-v) f) z = D v (D v f) z := by
  rw [D_neg_dir v (f := f),D,fderiv_neg]
  simp only [ContinuousLinearMap.neg_apply,map_neg,neg_neg,D]

def sides (A B : ℝ) (v : E) (f : E → F) := branch A B v f + branch (-A) B (-v) f

theorem smooth_sides (h : Smooth f z) (A B : ℝ) (v : E) : Smooth (sides A B v f) (0,z) :=
  (smooth_branch h A B v).add (smooth_branch h (-A) B (-v))

theorem D_add_smooth {g : E → F} (hf : Smooth f z) (hg : Smooth g z) (v : E) :
    D v (f+g) z = D v f z + D v g z :=
  DFunLike.congr_fun (fderiv_add hf.diff hg.diff) v

theorem DD_add_smooth {g : E → F} (hf : Smooth f z) (hg : Smooth g z) (v : E) :
    D v (D v (f+g)) z = D v (D v f) z + D v (D v g) z := by
  have he : D v (f+g) =ᶠ[𝓝 z] D v f + D v g :=
    (hf.near.and hg.near).mono fun _ h => D_add_smooth h.1 h.2 v
  exact (DFunLike.congr_fun he.fderiv_eq v).trans (D_add_smooth (hf.D v) (hg.D v) v)

theorem sides_deriv (h : Smooth f z) (A B : ℝ) (v : E) :
    D (1,0) (sides A B v f) (0,z) = 0 ∧
    D (1,0) (D (1,0) (sides A B v f)) (0,z) =
      (2:ℝ) • D v (D v f) z + (4*A) • D v f z + (4*B) • f z := by
  have ha := branch_deriv h A B v
  have hb := branch_deriv h (-A) B (-v)
  have hs := smooth_branch h A B v
  have ht := smooth_branch h (-A) B (-v)
  constructor
  · rw [sides,D_add_smooth hs ht,ha.1,hb.1,D_neg_dir v,Pi.neg_apply]
    module
  rw [sides,DD_add_smooth hs ht,ha.2,hb.2,DD_neg_dir,D_neg_dir v,Pi.neg_apply]
  module

end
end ZilberPink.Energy.Dirichlet.Weighted
