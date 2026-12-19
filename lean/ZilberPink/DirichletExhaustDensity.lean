import ZilberPink.DirichletExhaustDerivative

/-!
# Integrable bounds and pointwise convergence of the local densities
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set
open scoped Topology Matrix.Norms.Frobenius ComplexOrder MatrixOrder

noncomputable section

variable {r : ℕ} {H K : ℂ → Mat r} {z : ℂ} {s : ℝ} {f : ℂ → ℝ}

theorem density_clip_eq (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z)
    (h : (H z).PosDef) (k : (K z).PosDef) (hs : 0 < s) :
    Hermitian.density (clipField s H K) z =
      cartanSq (clip s (H z) (K z)) (clipVel s (H z) (K z) (fderiv ℝ H z 1) (fderiv ℝ K z 1)) +
      cartanSq (clip s (H z) (K z)) (clipVel s (H z) (K z) (fderiv ℝ H z Complex.I) (fderiv ℝ K z Complex.I)) := by
  exact congrArg₂ (· + ·) (congrArg (cartanSq _) (derivativeClip hh hk h k hs 1))
    (congrArg (cartanSq _) (derivativeClip hh hk h k hs Complex.I))

theorem density_clip_le (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z)
    (h : (H z).PosDef) (k : (K z).PosDef) (hs : 0 < s) :
    Hermitian.density (clipField s H K) z ≤ 4 * Hermitian.density H z + 6 * Hermitian.density K z := by
  rw [density_clip_eq hh hk h k hs]
  have h₁ := clip_bound h k hs (fderiv ℝ H z 1) (fderiv ℝ K z 1)
  have h₂ := clip_bound h k hs (fderiv ℝ H z Complex.I) (fderiv ℝ K z Complex.I)
  calc
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by unfold Hermitian.density; ring

private theorem inv_cont {H : Mat r} (h : H.PosDef) : ContinuousAt Inv.inv H := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (unitdet h).ne_zero

private theorem continuous_core {H : Mat r} (h : H.PosDef) (K : Mat r) :
    ContinuousAt (fun s : ℝ => (H⁻¹ + s • K⁻¹)⁻¹) 0 := by
  have he : ContinuousAt (fun s : ℝ => H⁻¹ + s • K⁻¹) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  exact (inv_cont h.inv).comp_of_eq he (by simp)

private theorem continuous_vel {H : Mat r} (h : H.PosDef) (K V W : Mat r) :
    ContinuousAt (fun s : ℝ => clipVel s H K V W) 0 := by
  have he := continuous_core h K
  have hv : ContinuousAt (fun s : ℝ => invVel H V + s • invVel K W) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hw : ContinuousAt (fun s : ℝ => s • W) 0 := continuousAt_id.smul continuousAt_const
  exact (((he.mul hv).mul he).neg).add hw

private theorem continuous_traceSq :
    Continuous (fun p : Mat r × Mat r => (p.1 * p.2 * p.1 * p.2ᴴ).trace.re) := by
  fun_prop

private theorem continuous_cartan {a b : ℝ → Mat r} (ha : ContinuousAt a 0)
    (hb : ContinuousAt b 0) (hp : (a 0).PosDef) :
    ContinuousAt (fun t => cartanSq (a t) (b t)) 0 := by
  have hi : ContinuousAt (fun s : ℝ => (a s)⁻¹) 0 := (inv_cont hp).comp ha
  have hg := hi.prodMk hb
  have hf := (continuous_traceSq (r := r)).continuousAt.comp hg
  exact hf

theorem cartanSq_clip_cont {H : Mat r} (h : H.PosDef) (K V W : Mat r) :
    ContinuousAt (fun s : ℝ => cartanSq (clip s H K) (clipVel s H K V W)) 0 := by
  have hc : ContinuousAt (fun s : ℝ => clip s H K) 0 :=
    (continuous_core h K).add (continuousAt_id.smul continuousAt_const)
  have hp : (clip 0 H K).PosDef := (clip_zero h K).symm ▸ h
  exact continuous_cartan hc (continuous_vel h K V W) hp

theorem density_clip_tendsto (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z)
    (h : (H z).PosDef) (k : (K z).PosDef) {s : ℕ → ℝ} (hp : ∀ n, 0 < s n)
    (ht : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => Hermitian.density (clipField (s n) H K) z) atTop (𝓝 (Hermitian.density H z)) := by
  have hv (v : ℂ) := (cartanSq_clip_cont h (K z) (fderiv ℝ H z v) (fderiv ℝ K z v)).tendsto.comp ht
  have he := (hv 1).add (hv Complex.I)
  simp only [clip_zero h,clipVel_zero h] at he
  exact he.congr' (.of_forall fun n => (density_clip_eq hh hk h k (hp n)).symm)

theorem density_blend_le (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z)
    (h : (H z).PosDef) (k : (K z).PosDef) (hf : ContDiffAt ℝ 1 f z) (ha : f z ∈ Icc 0 1)
    {d b : ℝ} (hd : d ∈ Ioc 0 1) (hb : 0 ≤ b) (hl : d • K z ≤ H z) (hu : H z ≤ b • K z) :
    Hermitian.density (blendField f H K) z ≤ 4 * (Hermitian.density H z + Hermitian.density K z) +
      2 * blendCost r d b * ‖fderiv ℝ f z‖^2 := by
  have he (v : ℂ) (hv : ‖v‖ = 1) :
      cartanSq (blendField f H K z) (fderiv ℝ (blendField f H K) z v) ≤
        4 * (cartanSq (H z) (fderiv ℝ H z v) + cartanSq (K z) (fderiv ℝ K z v)) +
          blendCost r d b * ‖fderiv ℝ f z‖^2 := by
    rw [derivativeBlend hh hk hf]
    have hg := (fderiv ℝ f z).le_opNorm v
    rw [hv,mul_one,Real.norm_eq_abs] at hg
    have he := pow_le_pow_left₀ (abs_nonneg _) hg 2
    rw [sq_abs] at he
    exact (blendVel_le h k ha hd hb hl hu _ _ _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left he (blendCost_nonneg _ _ _)) _)
  calc
    _ ≤ _ := add_le_add (he 1 norm_one) (he Complex.I Complex.norm_I)
    _ = _ := by unfold Hermitian.density; ring

end
end ZilberPink.Energy.Dirichlet
