import ZilberPink.DirichletBeltrami

/-!
# Parameter and spatial directions on the product of two planes
-/

namespace ZilberPink.Energy.Dirichlet

open Filter
open scoped Topology ContDiff

noncomputable section

abbrev Point := ℂ × ℂ
def hol : ℂ × ℂ := (1,-Complex.I)
def par (a : ℂ × ℂ) : Point × Point := ((a.1,0),(a.2,0))
def spa (a : ℂ × ℂ) : Point × Point := ((0,a.1),(0,a.2))

@[simp] theorem bar_par (a : ℂ × ℂ) : bar (par a) = par (bar a) := by simp [bar,par]
@[simp] theorem bar_spa (a : ℂ × ℂ) : bar (spa a) = spa (bar a) := by simp [bar,spa]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  {f : Point → F} {t z : ℂ} (h : Smooth f (t,z))

omit [NormedSpace ℂ F] in
theorem Smooth.par (h : Smooth f (t,z)) : Smooth (fun s => f (s,z)) t := by
  have ht : ContinuousAt (fun s : ℂ => (s,z)) t := continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.tendsto.eventually h] with y hy
  exact hy.comp y (contDiffAt_id.prodMk contDiffAt_const)

omit [NormedSpace ℂ F] in
theorem Smooth.spa (h : Smooth f (t,z)) : Smooth (fun s => f (t,s)) z := by
  have ht : ContinuousAt (fun s : ℂ => (t,s)) z := continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.tendsto.eventually h] with y hy
  exact hy.comp y (contDiffAt_const.prodMk contDiffAt_id)

def pderiv (f : Point → F) (x : Point) :=
  (fderiv ℝ f x).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)

omit [NormedSpace ℂ F] in
theorem Smooth.hasFDerivAt (h : Smooth f (t,z)) : HasFDerivAt (fun s => f (s,z)) (pderiv f (t,z)) t :=
  h.diff.hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk (hasFDerivAt_const z t))

omit [NormedSpace ℂ F] in
theorem Smooth.pderiv (h : Smooth f (t,z)) : ContinuousAt (pderiv f) (t,z) :=
  (h.at.continuousAt_fderiv (by simp)).clm_comp continuousAt_const

include h in
theorem W_par (a : ℂ × ℂ) : W (par a) f (t,z) = W a (fun s => f (s,z)) t := by
  simp only [W,D,Pi.add_apply,Pi.smul_apply,h.hasFDerivAt.fderiv]
  rfl

include h in
theorem W_spa (a : ℂ × ℂ) : W (spa a) f (t,z) = W a (fun s => f (t,s)) z := by
  have hd := h.diff.hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have he : fderiv ℝ (fun s => f (t,s)) z = (fderiv ℝ f (t,z)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ) := hd.fderiv
  simp only [W,D,Pi.add_apply,Pi.smul_apply,he]
  rfl

theorem Centered.of_holo {μ : Point → ℂ} (h : Smooth μ (t,z)) (h₀ : μ (t,z) = 0)
    (hh : ∀ᶠ y in 𝓝 (t,z), DifferentiableAt ℂ (fun s => μ (s,y.2)) y.1) : Centered μ (t,z) (par hol) := by
  refine ⟨h,h₀,?_⟩
  filter_upwards [h.near,hh] with y hy hd
  rw [bar_par,W_par hy]
  have he := (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  simp only [W,D,bar,hol,Pi.add_apply,Pi.smul_apply,neg_neg,he]
  change (fderiv ℂ _ _) 1 + Complex.I * (fderiv ℂ _ _) Complex.I = 0
  rw [show Complex.I = Complex.I • (1:ℂ) from (mul_one _).symm, map_smul]
  simp [smul_eq_mul,← mul_assoc]

end
end ZilberPink.Energy.Dirichlet
