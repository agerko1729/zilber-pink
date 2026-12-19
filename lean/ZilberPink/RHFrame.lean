import ZilberPink.RHSlice
import ZilberPink.RHAnalytic

/-!
# Reconstructing a horizontal holomorphic frame

Only the filtration-lowering part of the logarithmic derivative
of a real-differentiable frame affects the derivative of the flag.
Complex linearity of that part makes the normalized frame
holomorphic. Vanishing of entries that drop the index by more
than one then gives Griffiths transversality.
-/

namespace ZilberPink.Coordinates

open Filter LowerGauge
open scoped Matrix.Norms.Elementwise Topology

variable {d r : ℕ} {a : Fin r → ℤ} {H : Vec d → Mat r}

noncomputable def frameLogDerivative (H : Vec d → Mat r) (t v : Vec d) : Mat r :=
  (H t)⁻¹ * fderiv ℝ H t v

/-- Differential conditions on an adapted frame.
Only the lowering entries are tested. -/
structure HorizontalDifferential (a : Fin r → ℤ) (H : Vec d → Mat r) : Prop where
  basis : (H 0).det ≠ 0
  differentiable : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ H t
  linear_lower : ∀ᶠ t in 𝓝 0, ∀ (c : ℂ) v i j, a i < a j →
    frameLogDerivative H t (c • v) i j = c * frameLogDerivative H t v i j
  drop : ∀ v i j, a i < a j - 1 → frameLogDerivative H 0 v i j = 0

namespace HorizontalDifferential

variable (h : HorizontalDifferential a H)

include h

theorem differentiable_flagFrame : ∀ᶠ t in 𝓝 0,
    DifferentiableAt ℂ (flagFrame a (H 0) ∘ H) t := by
  have hc := h.differentiable.self_of_nhds.continuousAt.tendsto
  filter_upwards [h.differentiable, h.linear_lower,
    hc.eventually (analytic_flagFrame a h.basis).eventually_analyticAt,
    hc.eventually (eventually_deriv_flagFrame_upper a h.basis)] with t hd hl ha hu
  let D := fderiv ℂ (flagFrame a (H 0)) (H t)
  let G := fderiv ℝ H t
  let T := (D.restrictScalars ℝ).comp G
  have ht : HasFDerivAt (flagFrame a (H 0) ∘ H) T t :=
    (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp t hd.hasFDerivAt
  have hs (c : ℂ) (v : Vec d) : T (c • v) = c • T v := by
    change D (G (c • v)) = c • D (G v)
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    apply hu
    intro i j hij
    rw [mul_sub, mul_smul_comm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mpr (hl c v i j hij)
  let S : Vec d →L[ℂ] Mat r :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := hs
      cont := T.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ ht (show S.restrictScalars ℝ = T from rfl)).differentiableAt

theorem analytic_flagFrame : AnalyticAt ℂ (flagFrame a (H 0) ∘ H) 0 := by
  refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
  apply ComplexGerms.analyticAt_of_eventually_differentiableAt
  exact h.differentiable_flagFrame.mono fun _ ht => differentiableAt_pi.mp (differentiableAt_pi.mp ht i) j

theorem tangent_flagFrame (v : Vec d) :
    tangent (flagFrame a (H 0) ∘ H) v = H 0 * loweringPart a (frameLogDerivative H 0 v) := by
  let F := flagFrame a (H 0) ∘ H
  have hf : DifferentiableAt ℂ F 0 := h.differentiable_flagFrame.self_of_nhds
  have ht : tangent F v = fderiv ℂ F 0 v := by
    ext i j
    unfold tangent
    rw [fderiv_apply (differentiableAt_pi.mp hf i) j, fderiv_apply hf i]
    rfl
  have hp := (LowerGauge.analytic_flagFrame a h.basis).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have he := (hf.hasFDerivAt.restrictScalars ℝ).unique
    (hp.comp 0 h.differentiable.self_of_nhds.hasFDerivAt)
  have he' : fderiv ℂ F 0 v = fderiv ℂ (flagFrame a (H 0)) (H 0) (fderiv ℝ H 0 v) :=
    DFunLike.congr_fun he v
  rw [ht, he', deriv_flagFrame a h.basis]
  rfl

theorem horizontalFrame : HorizontalFrame a H (flagFrame a (H 0) ∘ H) := by
  refine ⟨fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h.analytic_flagFrame i) j,
    h.differentiable.self_of_nhds.continuousAt.tendsto.eventually (eventually_flagFrame a h.basis),
    fun v j => ?_⟩
  rw [Function.comp_apply, flagFrame_self a h.basis, h.tangent_flagFrame]
  refine ⟨fun i => loweringPart a (frameLogDerivative H 0 v) i j, ?_, rfl⟩
  intro i hi
  have hij : a i < a j - 1 := lt_of_not_ge hi
  exact (if_pos (by omega)).trans (h.drop v i j hij)

theorem exists_horizontalFrame {A : Vec d → Mat r}
    (he : ∀ᶠ t in 𝓝 0, ∀ p, step a (H t) p = step a (A t) p) :
    ∃ F, HorizontalFrame a A F := by
  have hF := h.horizontalFrame
  refine ⟨_, hF.analytic, ?_, hF.horizontal⟩
  exact (hF.flags.and he).mono fun _ ht => ⟨ht.1.1, fun p => (ht.1.2 p).trans (ht.2 p)⟩

end HorizontalDifferential
end ZilberPink.Coordinates
