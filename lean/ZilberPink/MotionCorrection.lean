import Mathlib.Analysis.Calculus.Deriv.Prod
import ZilberPink.ZVConfiguration

/-!
# Correcting a first-order interpolation to hit each puncture exactly
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

open Cut
variable {ι : Type*} [Fintype ι] {p : ι → ℂ} (B : MotionBumps p)
    {f : ℂ → ι → ℂ} {a : ℂ} {u : ι → ℂ} {ε : ℝ}

def remainder (f : ℂ → ι → ℂ) (u : ι → ℂ) (a t : ℂ) := f t - (t-a) • u

theorem remainder_zero (hf : ∀ i, HasDerivAt (fun t => f t i) (u i) a) :
    HasDerivAt (remainder f u a) 0 a := by
  have hd : HasDerivAt f u a := hasDerivAt_pi.mpr hf
  have he := hd.fun_sub (((hasDerivAt_id' a).sub_const a).smul_const u)
  rw [one_smul,sub_self] at he
  exact he

theorem small_correction (hp : f a = p) (hf : ∀ i, HasDerivAt (fun t => f t i) (u i) a) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 a, ∀ z, ‖fderiv ℝ (B.motion (remainder f u a t)) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ ε*dist t a := by
  obtain ⟨S,hS,L,_,hl⟩ := uniform_motion_differential B.compact_disks (fun _ _ => B.smooth.contDiffAt)
    (Eventually.of_forall fun t _ hz => B.outside t hz) B.at_center
  have hd := remainder_zero hf
  have he : remainder f u a a = p := by simp [remainder,hp]
  have hm := hd.continuousAt.tendsto
  rw [he] at hm
  have ht := hd.isLittleO.bound (div_pos hε (by positivity : 0 < (L:ℝ)+1))
  filter_upwards [hm.eventually hS,ht] with t htS ht z
  have hv := hl _ htS p (mem_of_mem_nhds hS) z
  rw [B.at_center,fderiv_id] at hv
  refine hv.trans ?_
  have hw : dist (remainder f u a t) p ≤ ε/((L:ℝ)+1)*dist t a := by
    simpa only [he,smul_zero,sub_zero,dist_eq_norm] using ht
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hw
  nlinarith only [hw,dist_nonneg (x := remainder f u a t) (y := p)]

end
end ZilberPink.Energy.Motion
