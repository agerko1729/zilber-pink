import ZilberPink.CMSeparateNorm
import Mathlib.Analysis.Complex.Schwarz

/-!
# Pseudohyperbolic distance between upper half-plane periods
-/

namespace ZilberPink.Legendre.CM

open Complex Function
open scoped ComplexConjugate
noncomputable section

def diskDist (z w : ℂ) : ℝ := ‖z-w‖/‖z-conj w‖

private theorem denom {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : z-conj w ≠ 0 := by
  intro h
  have he := congrArg im h
  simp only [sub_im,conj_im,zero_im] at he
  linarith only [he,hz,hw]

theorem diskDist_comm (z w : ℂ) : diskDist z w = diskDist w z := by
  have he : ‖z-conj w‖ = ‖w-conj z‖ := by
    rw [← norm_conj (z-conj w),map_sub,conj_conj,norm_sub_rev]
  rw [diskDist,diskDist,he,norm_sub_rev z w]

theorem diskDist_lt {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) {m : ℝ} (hm : diskDist z w * m < 1) :
    (m-1)*‖z-w‖ < 2*w.im := by
  have hh : ‖w-conj w‖ = 2*w.im := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    simp only [Complex.sq_norm,normSq_apply,sub_im,sub_re,conj_im,conj_re]
    ring
  have he : ‖z-conj w‖ ≤ ‖z-w‖+2*w.im := by
    rw [← hh,show z-conj w=(z-w)+(w-conj w) by ring]
    exact norm_add_le _ _
  rw [diskDist,div_mul_eq_mul_div,div_lt_one (norm_pos_iff.mpr (denom hz hw))] at hm
  linarith only [he,hm]

theorem diskDist_schwarz {f : ℂ → ℂ} (hf : ∀ t, ‖t‖ < 1 → AnalyticAt ℂ f t ∧ 0 < (f t).im)
    {t : ℂ} (ht : ‖t‖ < 1) : diskDist (f t) (f 0) ≤ ‖t‖ := by
  let g := fun z => (f z-f 0)/(f z-conj (f 0))
  have h₀ := (hf 0 (by simp)).2
  have ha : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    intro z hz
    obtain ⟨h,h'⟩ := hf z (mem_ball_zero_iff.mp hz)
    exact ((h.sub analyticAt_const).div (h.sub analyticAt_const)
      (denom h' h₀)).differentiableAt.differentiableWithinAt
  have hb : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro z hz
    have h := (hf z (mem_ball_zero_iff.mp hz)).2
    rw [mem_closedBall_zero_iff]
    unfold g
    rw [norm_div,div_le_one (norm_pos_iff.mpr (denom h h₀))]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,normSq_apply,sub_im,sub_re,conj_im,conj_re]
    linarith only [mul_pos h h₀]
  simpa only [g,norm_div,diskDist] using Complex.norm_le_norm_of_mapsTo_ball ha hb (by simp [g]) ht

end
end ZilberPink.Legendre.CM
