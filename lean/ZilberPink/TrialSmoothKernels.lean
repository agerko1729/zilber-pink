import ZilberPink.YDMollify

/-!
# Approximation of compactly supported fields and their first derivatives
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff


def radius (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

def φ (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨radius n/2,radius n,half_pos (radius_pos n),half_lt_self (radius_pos n)⟩

theorem tends : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℂ → E)

def avg (n : ℕ) := Weak.mollify (φ n) f

theorem smooth (hf : Continuous f) (n : ℕ) : ContDiff ℝ ∞ (avg f n) :=
  (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed hf.locallyIntegrable

omit [FiniteDimensional ℝ E] in
theorem deriv (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (n : ℕ) (x : ℂ) :
    fderiv ℝ (avg f n) x = avg (fderiv ℝ f) n x :=
  (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (φ n).continuous_normed.locallyIntegrable hf x).fderiv

theorem tendsto (hf : Continuous f) (x : ℂ) :
    Tendsto (fun p : ℕ × ℂ => avg f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right (φ := fun p : ℕ × ℂ => φ p.1) (tends.comp tendsto_fst)
    (.of_forall fun _ => hf.aestronglyMeasurable) ((hf.tendsto x).comp tendsto_snd) tendsto_snd

theorem tendsto_deriv (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (x : ℂ) :
    Tendsto (fun p : ℕ × ℂ => fderiv ℝ (avg f p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ f x)) := by
  simp only [deriv f hc hf]
  exact tendsto _ (hf.continuous_fderiv (by simp)) x

end
end ZilberPink.Energy.TrialSmooth
