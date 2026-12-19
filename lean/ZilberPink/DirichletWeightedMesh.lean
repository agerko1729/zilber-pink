import ZilberPink.DirichletWeightedBranch

/-!
# Symmetric four-point averages with drift
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E}

theorem D_smul_real (h : Smooth f z) (k : ℝ) (v : E) :
    D v (k • f) z = k • D v f z := DFunLike.congr_fun (fderiv_const_smul h.diff k) v

theorem DD_smul_real (h : Smooth f z) (k : ℝ) (v : E) :
    D v (D v (k • f)) z = k • D v (D v f) z := by
  have he : D v (k • f) =ᶠ[𝓝 z] k • D v f := h.near.mono fun _ hy => D_smul_real hy k v
  exact (DFunLike.congr_fun he.fderiv_eq v).trans (D_smul_real (h.D v) k v)

def mesh (A B C D : ℝ) (v w : E) (f : E → F) :=
  (1/4:ℝ) • (sides A B v f + sides C D w f)

theorem mesh_zero (A B C d : ℝ) (v w : E) (f : E → F) (z : E) : mesh A B C d v w f (0,z) = f z := by
  simp only [mesh,sides,branch,Pi.add_apply,Pi.smul_apply,mul_zero,add_zero,zero_pow two_ne_zero,
    one_smul,zero_smul]
  module

theorem smooth_mesh (h : Smooth f z) (A B C d : ℝ) (v w : E) : Smooth (mesh A B C d v w f) (0,z) :=
  ((smooth_sides h A B v).add (smooth_sides h C d w)).mono fun _ hy => hy.const_smul _

theorem mesh_deriv (h : Smooth f z) (A B C d : ℝ) (v w : E) :
    D (1,0) (mesh A B C d v w f) (0,z) = 0 ∧
    D (1,0) (D (1,0) (mesh A B C d v w f)) (0,z) =
      (1/2:ℝ) • (D v (D v f) z + D w (D w f) z) + A • D v f z + C • D w f z + (B+d) • f z := by
  have ha := sides_deriv h A B v
  have hb := sides_deriv h C d w
  have hs := smooth_sides h A B v
  have ht := smooth_sides h C d w
  constructor
  · rw [mesh,D_smul_real (hs.add ht),D_add_smooth hs ht,ha.1,hb.1,add_zero,smul_zero]
  rw [mesh,DD_smul_real (hs.add ht),DD_add_smooth hs ht,ha.2,hb.2]
  module

def step (c : ℂ) (f : ℂ → ℝ) := mesh (2*c.re) (c.re^2) (-(2*c.im)) (c.im^2) 1 Complex.I f

theorem step_apply (c : ℂ) (f : ℂ → ℝ) (s : ℝ) (z : ℂ) :
    step c f (s,z) = ((1+s*c.re)^2 * f (z+s • (1:ℂ)) + (1-s*c.re)^2 * f (z-s • (1:ℂ)) +
      (1-s*c.im)^2 * f (z+s • Complex.I) + (1+s*c.im)^2 * f (z-s • Complex.I))/4 := by
  simp only [step,mesh,sides,branch,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_neg,← sub_eq_add_neg]
  ring

theorem step_deriv {f : ℂ → ℝ} {z : ℂ} (h : Smooth f z) (c : ℂ) :
    D (1,0) (step c f) (0,z) = 0 ∧ D (1,0) (D (1,0) (step c f)) (0,z) = operator c f z / 2 := by
  obtain ⟨ha,hb⟩ := mesh_deriv h (2*c.re) (c.re^2) (-(2*c.im)) (c.im^2) 1 Complex.I
  refine ⟨ha,?_⟩
  rw [step,hb,operator,Complex.sq_norm,Complex.normSq_apply]
  unfold Weak.lap Weak.partialDeriv D
  simp only [smul_eq_mul]
  ring

theorem step_bound {K : Set ℂ} {f : ℂ → ℝ} (hk : IsCompact K) (hf : ContDiff ℝ ∞ f) (c : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ K,
      |step c f (x,z) - f z - (x^2/4)*operator c f z| ≤ C*x^3 := by
  have hA (a b : ℝ) (v : ℂ) : ContDiff ℝ ∞ (branch a b v f) := by unfold branch; fun_prop
  have ha : ContDiff ℝ ∞ (step c f) := (((hA _ _ _).add (hA _ _ _)).add
    ((hA _ _ _).add (hA _ _ _))).const_smul (1/4 : ℝ)
  obtain ⟨C,hC,hb⟩ := uniform_time_bound hk ha
  refine ⟨C,hC,fun x hx z hz => ?_⟩
  have ht := hb x hx z hz
  have he := step_deriv (show Smooth f z from .of_forall fun _ => hf.contDiffAt) c
  rw [he.1,he.2,mul_zero,sub_zero,show step c f (0,z) = f z from mesh_zero _ _ _ _ _ _ _ _,
    show x^2/2*(operator c f z/2) = x^2/4*operator c f z by ring] at ht
  exact ht

end
end ZilberPink.Energy.Dirichlet.Weighted
