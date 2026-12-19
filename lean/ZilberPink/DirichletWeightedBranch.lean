import ZilberPink.DirichletWeightedTaylor

/-!
# A translated trial with a quadratic weight
-/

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
