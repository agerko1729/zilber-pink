import ZilberPink.DirichletWeightedMesh

/-!
# Derivatives of a scalar trial along real lines
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Filter Set
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem line_jet {f : E → ℝ} {z : E} (h : Smooth f z) (v : E) :
    let g := fun s : ℝ => f (z+s • v)
    (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ g s) ∧
      HasDerivAt g (D v f z) 0 ∧ HasDerivAt (deriv g) (D v (D v f) z) 0 := by
  have ht : Tendsto (fun s : ℝ => z+s • v) (𝓝 0) (𝓝 z) := by
    simpa only [zero_smul,add_zero] using (show Continuous (fun s : ℝ => z+s • v) by fun_prop).tendsto 0
  have hd : ∀ᶠ s in 𝓝 0, HasDerivAt (fun u : ℝ => f (z+u • v)) (D v f (z+s • v)) s :=
    (ht.eventually h.near).mono fun _ hs => along z v _ hs.diff
  have he : z+(0:ℝ) • v = z := by simp
  have hh := along z v 0 (he.symm ▸ (h.D v).diff)
  simp only [zero_smul,add_zero] at hh
  exact ⟨hd.mono fun _ hu => hu.differentiableAt,by simpa only [he] using hd.self_of_nhds,
    hh.congr_of_eventuallyEq (hd.mono fun _ hu => hu.deriv)⟩

theorem imag_DD_zero {g : ℂ → ℝ} (h : Smooth g 0) (he : ∀ s : ℂ, s.re = 0 → g s = g 0) :
    D Complex.I (D Complex.I g) 0 = 0 := by
  have hc : (fun s : ℝ => g (0+s • Complex.I)) = fun _ => g 0 := funext fun _ => he _ (by simp)
  have ht := (line_jet h Complex.I).2.2.deriv
  rw [hc,show deriv (fun _ : ℝ => g 0) = (fun _ => 0) from funext fun _ => deriv_const _ _,deriv_const] at ht
  exact ht.symm

theorem real_jet {f : ℂ → ℝ} (h : Smooth f 0) :
    let g := fun s : ℝ => f s
    (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ g s) ∧
      HasDerivAt g (D 1 f 0) 0 ∧ HasDerivAt (deriv g) (D 1 (D 1 f) 0) 0 := by
  have he : (fun s : ℝ => f (0+s • (1:ℂ))) = fun s : ℝ => f s := by funext s; simp
  simpa only [he] using line_jet h 1

theorem step_jet {f : ℂ → ℝ} {z : ℂ} (h : Smooth f z) (c : ℂ) :
    let g := fun s : ℝ => step c f (s,z)
    (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ g s) ∧
      HasDerivAt g 0 0 ∧ HasDerivAt (deriv g) (operator c f z / 2) 0 := by
  have he : (fun s : ℝ => step c f ((0,z)+s • (1,0))) = fun s : ℝ => step c f (s,z) := by funext s; simp
  have hs : Smooth (step c f) (0,z) := smooth_mesh h _ _ _ _ _ _
  simpa only [he,(step_deriv h c).1,(step_deriv h c).2] using line_jet hs (1,0)

theorem cubic_lower {f : ℝ → ℝ} {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (h0 : f 0 = 0)
    (h1 : deriv f 0 = 0) (h2 : 0 ≤ deriv (deriv f) 0)
    (hf : ∀ t ∈ Icc 0 s, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      DifferentiableAt ℝ (deriv (deriv f)) t ∧ |deriv (deriv (deriv f)) t| ≤ C) :
    -(C*s^3) ≤ f s := by
  have hh (t : ℝ) (ht : t ∈ Icc 0 s) : |deriv (deriv f) t - deriv (deriv f) 0| ≤ C*s := by
    have hu := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hv => (hf u hv).2.2.1.hasDerivAt.hasDerivWithinAt) (fun u hv => (hf u hv).2.2.2)
      (left_mem_Icc.mpr hs) ht
    rw [sub_zero,Real.norm_of_nonneg ht.1] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left ht.2 hC)
  have he := (abs_le.mp (cubic_bound hs hC (fun t ht => (hf t ht).1.hasDerivAt)
    (fun t ht => (hf t ht).2.1.hasDerivAt) hh)).1
  rw [h0,h1,mul_zero,sub_zero,sub_zero] at he
  exact he.trans (sub_le_self _ (by positivity))

end
end ZilberPink.Energy.Dirichlet.Weighted
