import ZilberPink.DirichletWeightedOperator
import ZilberPink.YDMollify

/-!
# Constant drift operators commute with smoothing
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set Metric MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution
noncomputable section

private def conv (f q : ℂ → ℝ) : ℂ → ℝ := f ⋆[lsmul ℝ ℝ, volume] q

private theorem conv_eq (f q : ℂ → ℝ) (x : ℂ) :
    conv f q x = ∫ y, f (x-y) * q y := convolution_eq_swap _

variable {f q : ℂ → ℝ}

private theorem D_conv (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hq : LocallyIntegrable q) (v : ℂ) : D v (conv f q) = conv (D v f) q := by
  funext x
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let A := ContinuousLinearMap.apply ℝ ℝ v
  have hd := hc.hasFDerivAt_convolution_left L (hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)) hq x
  have hi := (hc.fderiv ℝ).convolutionExists_left (L.precompL ℂ) (hf.continuous_fderiv (by simp)) hq x
  change A (fderiv ℝ (f ⋆[L, volume] q) x) = _
  rw [hd.fderiv]
  change A (∫ y, L.precompL ℂ (fderiv ℝ f y) (q (x-y))) = _
  rw [← A.integral_comp_comm hi]
  rfl

private theorem operator_conv (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hq : LocallyIntegrable q) (c x : ℂ) :
    operator c (conv f q) x = ∫ y, operator c f (x-y) * q y := by
  have hi {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
      Integrable (fun y => g (x-y)*q y) :=
    (hk.convolutionExists_left (lsmul ℝ ℝ) hg.continuous hq x).integrable_swap
  have h1 (v : ℂ) := hi (contDiff_D hf v) (hc.fderiv_apply ℝ v)
  have h2 (v : ℂ) := hi (contDiff_D (contDiff_D hf v) v) ((hc.fderiv_apply ℝ v).fderiv_apply ℝ v)
  have he (y : ℂ) : operator c f (x-y) * q y =
      D 1 (D 1 f) (x-y) * q y + D Complex.I (D Complex.I f) (x-y) * q y +
        4 * (c.re * (D 1 f (x-y) * q y) - c.im * (D Complex.I f (x-y) * q y)) +
          2*‖c‖^2 * (f (x-y)*q y) := by
    unfold operator Weak.lap Weak.partialDeriv D
    ring
  have ha := (h2 1).add (h2 Complex.I)
  have hb := ((h1 1).const_mul c.re).sub ((h1 Complex.I).const_mul c.im)
  have h3 := integral_add (ha.add (hb.const_mul 4)) ((hi hf hc).const_mul (2*‖c‖^2))
  have h4 := integral_add ha (hb.const_mul 4)
  simp only [Pi.add_apply,Pi.sub_apply] at h3 h4
  simp_rw [he]
  rw [h3,h4,integral_add (h2 1) (h2 Complex.I),integral_const_mul,
    integral_sub ((h1 1).const_mul c.re) ((h1 Complex.I).const_mul c.im)]
  change D 1 (D 1 _) x + D Complex.I (D Complex.I _) x + _ + _ = _
  have hD (v : ℂ) := D_conv (contDiff_D hf v) (hc.fderiv_apply ℝ v) hq v
  simp only [integral_const_mul,D_conv hf hc hq,hD,conv_eq]

theorem Distribution.mollify_nonneg {U : Set ℂ} (h : Distribution U q) (hq : LocallyIntegrable q)
    (φ : ContDiffBump (0 : ℂ)) {x : ℂ} (hx : closedBall x φ.rOut ⊆ U) (c : ℂ) :
    0 ≤ operator c (Weak.mollify φ q) x := by
  let k := φ.normed volume
  have hk : ContDiff ℝ ∞ k := φ.contDiff_normed
  let g := fun y => k (x-y)
  have hg : ContDiff ℝ ∞ g := hk.comp (contDiff_const.sub contDiff_id)
  have hs : tsupport g ⊆ closedBall x φ.rOut := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    have he : x-y ∈ support (φ.normed volume) := hy
    rw [φ.support_normed_eq,mem_ball,dist_zero_right] at he
    simpa only [mem_closedBall,dist_comm y x,dist_eq_norm] using he.le
  have hc := h c g hg (isCompact_closedBall _ _ |>.of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans hx) (fun y => φ.nonneg_normed _)
  change 0 ≤ operator c (conv k q) x
  rw [operator_conv hk φ.hasCompactSupport_normed hq]
  simpa only [g,operator_reflect hk] using hc

end
end ZilberPink.Energy.Dirichlet.Weighted
