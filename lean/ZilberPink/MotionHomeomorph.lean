import ZilberPink.MotionExtension
import ZilberPink.MotionCorrection
import ZilberPink.MotionCoefficients

/-!
# Plane diffeomorphisms with first-order control of dilatation
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

open Dilatation Cut

def SmallMotion {ι : Type*} (p q : ι → ℂ) (C : ℝ) : Prop :=
  ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 (e : ℂ → ℂ) ∧ ContDiff ℝ 1 (e.symm : ℂ → ℂ) ∧
    (∀ i, e (p i) = q i) ∧ ∀ x,
      ‖fderiv ℝ e x - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16 ∧
      ‖antiCoeff (fderiv ℝ e x)‖ ≤ C * ‖linearCoeff (fderiv ℝ e x)‖

private theorem linear_step {y z v w t a s : ℂ} {B D : ℝ}
    (h : ‖y-v‖ ≤ B*dist t a) (he : ‖z-s*v‖ ≤ D) (hw : w = y+(t-a)*z) :
    ‖w-(1+(t-a)*s)*v‖ ≤ (B+D)*dist t a := by
  rw [hw,show y+(t-a)*z-(1+(t-a)*s)*v = (y-v)+(t-a)*(z-s*v) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,← dist_eq_norm t a]
  nlinarith only [h,mul_le_mul_of_nonneg_left he (dist_nonneg (x := t) (y := a))]

variable {ι : Type*} [Fintype ι] {p : ι ↪ ℂ} {f : ℂ → ι → ℂ} {u : ι → ℂ} {a : ℂ} {C R : ℝ}

theorem Extends.motions (h : Extends p u C) (hp : f a = p)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (u i) a) (hr : 2*C < R) :
    ∀ᶠ t in 𝓝 a, SmallMotion p (f t) (R*dist t a) := by
  obtain ⟨W,S,M,hW,hp',hS⟩ := h
  obtain ⟨B⟩ := exists_motionBumps p.injective
  let ε := R/2-C
  have hc := small_correction B hp hf (show 0 < ε by unfold ε; linarith)
  have hb : ∀ᶠ t in 𝓝 a, (ε + M)*dist t a ≤ 1/16 := by
    have ht : Continuous (fun t => (ε + M)*dist t a) := continuous_const.mul (continuous_id.dist continuous_const)
    exact (ht.tendsto a).eventually (eventually_le_nhds (by simp))
  filter_upwards [hc,hb] with t hc hb
  let G := B.motion (remainder f u a t)
  let F := fun x => G x + (t-a)*W x
  have hG : ContDiff ℝ 1 G := B.smooth_plane _
  have hF : ContDiff ℝ 1 F := hG.add (contDiff_const.mul hW)
  have hd (x v) : fderiv ℝ F x v = fderiv ℝ G x v + (t-a)*fderiv ℝ W x v := by
    have ht := (hG.differentiable one_ne_zero x).hasFDerivAt.fun_add
      ((hW.differentiable one_ne_zero x).hasFDerivAt.const_mul (t-a))
    exact DFunLike.congr_fun ht.fderiv v
  have he (x) : ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16 ∧
      ‖antiCoeff (fderiv ℝ F x)‖ ≤ R*dist t a * ‖linearCoeff (fderiv ℝ F x)‖ := by
    have hh (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ G x v-v‖ ≤ ε*dist t a :=
      (((fderiv ℝ G x - ContinuousLinearMap.id ℝ ℂ).le_opNorm v).trans
        (mul_le_of_le_one_right (norm_nonneg _) hv)).trans (hc x)
    rw [show R*dist t a = 2*((ε+C)*dist t a) by unfold ε; ring]
    apply distortion (a := 1+(t-a)*S x)
    · intro v hv
      have hM : ‖fderiv ℝ W x v - 0*v‖ ≤ M := by simpa using (hS x v hv).1
      simpa only [mul_zero,add_zero,one_mul] using (linear_step (hh v hv) hM (hd x v)).trans hb
    exact fun v hv => linear_step (hh v hv) (hS x v hv).2 (hd x v)
  obtain ⟨e,hf',hi⟩ := exists_diffeomorphism hF fun x => (he x).1
  refine ⟨e,hf'.symm ▸ hF,hi,fun i => ?_,by rwa [hf']⟩
  rw [hf']
  simp [F,G,hp',remainder]

end
end ZilberPink.Energy.Motion
