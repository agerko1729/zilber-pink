import ZilberPink.YDWeight
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Moving a derivative from a locally Lipschitz function onto a test
-/

namespace ZilberPink.Energy.Weak

open Set Filter MeasureTheory Function Metric
open scoped Topology ContDiff

noncomputable section

variable {U B : Set ℂ} {u q : ℂ → ℝ}

def partialDeriv (v : ℂ) (f : ℂ → ℝ) (x : ℂ) : ℝ := fderiv ℝ f x v

private theorem global_parts {K L : NNReal} (hu : LipschitzWith K u) (hq : LipschitzWith L q)
    (hc : HasCompactSupport q) (v : ℂ) :
    (∫ x, partialDeriv v u x * q x) = -(∫ x, partialDeriv v q x * u x) := by
  have he := hu.integral_lineDeriv_mul_eq (μ := volume) hq hc v
  calc
    _ = ∫ x, lineDeriv ℝ u x v * q x := integral_congr_ae ((hu.ae_differentiableAt (μ := volume)).mono
      fun x hx => by dsimp only; rw [hx.lineDeriv_eq_fderiv]; rfl)
    _ = _ := he
    _ = _ := by
      rw [← integral_neg]
      refine integral_congr_ae ((hq.ae_differentiableAt (μ := volume)).mono fun x hx => ?_)
      dsimp only
      rw [hx.lineDeriv_eq_fderiv,map_neg,neg_mul]
      rfl

theorem directional_parts (hU : IsOpen U) (hB : IsCompact B) (hsub : B ⊆ U)
    (hu : LocallyLipschitzOn U u) (hq : LocallyLipschitzOn U q) (hs : tsupport q ⊆ B) (v : ℂ) :
    (∫ x in B, partialDeriv v u x * q x) = -(∫ x in B, partialDeriv v q x * u x) := by
  have hc : HasCompactSupport q := hB.of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨L,hL⟩ := compact_lipschitz hU hq hc (hs.trans hsub)
  obtain ⟨r,hr,h⟩ := hB.exists_cthickening_subset_open hU hsub
  obtain ⟨K,hK⟩ := (hu.mono h).exists_lipschitzOnWith_of_compact hB.cthickening
  obtain ⟨f,hf,he⟩ := hK.extend_real
  have hg (x : ℂ) (hx : x ∈ B) : u =ᶠ[𝓝 x] f := by
    filter_upwards [ball_mem_nhds x hr] with y hy
    exact he (mem_cthickening_of_dist_le y x _ _ hx (mem_ball.mp hy).le)
  have hm := hB.isClosed.measurableSet
  have h₁ : (∫ x in B, partialDeriv v u x * q x) = ∫ x, partialDeriv v f x * q x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (f := fun x => partialDeriv v f x * q x)
      (fun x hx => by dsimp only; rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)),mul_zero])]
    refine setIntegral_congr_fun hm fun x hx => ?_
    simp only [partialDeriv,(hg x hx).fderiv_eq]
  have h₂ : (∫ x in B, partialDeriv v q x * u x) = ∫ x, partialDeriv v q x * f x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (f := fun x => partialDeriv v q x * f x)
      (fun x hx => by dsimp only; rw [partialDeriv,fderiv_of_notMem_tsupport ℝ (fun ht => hx (hs ht)),ContinuousLinearMap.zero_apply,zero_mul])]
    refine setIntegral_congr_fun hm fun x hx => ?_
    simp only [(hg x hx).eq_of_nhds]
  rw [h₁,h₂,global_parts hf hL hc]

theorem partial_integrable (hU : IsOpen U) (hB : IsCompact B) (hsub : B ⊆ U)
    (hu : LocallyLipschitzOn U u) (hq : ContinuousOn q U) (v : ℂ) :
    IntegrableOn (fun x => partialDeriv v u x * q x) B := by
  have h : IntegrableOn (partialDeriv v u) B :=
    integrable_pair hU hB hsub measurable_const (integrableOn_const hB.measure_ne_top) hu
  simpa only [smul_eq_mul,mul_comm] using integrable_factor hB hsub h hq

theorem pair_directions (q u : ℂ → ℝ) (x : ℂ) :
    fderiv ℝ q x (gradient u x) =
      partialDeriv 1 u x * partialDeriv 1 q x +
        partialDeriv Complex.I u x * partialDeriv Complex.I q x := by
  have h (v : ℂ) : inner ℝ v (gradient u x) = fderiv ℝ u x v := by
    rw [real_inner_comm,gradient,← InnerProductSpace.toDual_apply_apply,
      (InnerProductSpace.toDual ℝ ℂ).apply_symm_apply]
  rw [← Complex.orthonormalBasisOneI.sum_repr' (gradient u x),map_sum]
  simp only [Fin.sum_univ_two,map_smul,smul_eq_mul,h,Complex.coe_orthonormalBasisOneI,
    Matrix.cons_val_zero,Matrix.cons_val_one,partialDeriv]

def lap (q : ℂ → ℝ) (x : ℂ) : ℝ :=
  partialDeriv 1 (partialDeriv 1 q) x + partialDeriv Complex.I (partialDeriv Complex.I q) x

theorem smooth_partial (h : ContDiff ℝ ∞ q) (v : ℂ) : ContDiff ℝ ∞ (partialDeriv v q) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem smooth_lap (h : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ (lap q) :=
  (smooth_partial (smooth_partial h _) _).add (smooth_partial (smooth_partial h _) _)

theorem test_parts (hU : IsOpen U) (hB : IsCompact B) (hsub : B ⊆ U)
    (hu : LocallyLipschitzOn U u) (hq : ContDiff ℝ ∞ q) (hs : tsupport q ⊆ B) :
    -(∫ x, fderiv ℝ q x (gradient u x)) = ∫ x in B, lap q x * u x := by
  have hd (v : ℂ) : LocallyLipschitzOn U (partialDeriv v q) :=
    ((smooth_partial hq v).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn
  have he (v : ℂ) := directional_parts hU hB hsub hu (hd v) ((tsupport_fderiv_apply_subset ℝ v).trans hs) v
  have hi (v : ℂ) := partial_integrable hU hB hsub hu (hd v).continuousOn v
  have hi' (v : ℂ) := partial_integrable hU hB hsub (hd v) hu.continuousOn v
  rw [← pair_on hs]
  simp_rw [pair_directions,lap,add_mul]
  rw [integral_add (hi 1) (hi Complex.I),integral_add (hi' 1) (hi' Complex.I),he,he]
  ring

end
end ZilberPink.Energy.Weak
