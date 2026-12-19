import ZilberPink.ZVComplex
import ZilberPink.ZVPunctures

/-!
# Holomorphic dependence after recentering a smooth motion

At a fixed spatial point, the two complex coefficients
depend holomorphically on the labeled puncture positions.
At the new center they are one and zero.
-/

namespace ZilberPink.Energy.Cut.MotionBumps

open Function Dilatation
open scoped Topology

variable {J : Type*} [Fintype J] {q : J → ℂ} (B : MotionBumps q)

theorem differential (t : J → ℂ) (z v : ℂ) :
    fderiv ℝ (B.motion t) z v = v + ∑ i, (fderiv ℝ (B.bump i) z v) • (t i - q i) := by
  have h (i : J) : DifferentiableAt ℝ (B.bump i) z :=
    (show ContDiffAt ℝ 1 (B.bump i) z from (B.bump i).contDiffAt).differentiableAt one_ne_zero
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h i).hasFDerivAt.smul_const (t i - q i))
  have he := ((hasFDerivAt_id z).add hs).fderiv
  change fderiv ℝ (B.motion t) z = _ at he
  rw [he]
  simp

theorem analytic_differential (z v : ℂ) (t : J → ℂ) :
    AnalyticAt ℂ (fun p => fderiv ℝ (B.motion p) z v) t := by
  simp_rw [B.differential,Complex.real_smul]
  refine analyticAt_const.add (Finset.univ.analyticAt_fun_sum fun i _ => ?_)
  exact analyticAt_const.mul (((ContinuousLinearMap.proj i : (J → ℂ) →L[ℂ] ℂ).analyticAt t).sub analyticAt_const)

noncomputable def beltramiParameter (g : ℂ → ℂ) (z : ℂ) (t : J → ℂ) : ℂ :=
  antiCoeff (fderiv ℝ (B.motion t ∘ g) z) / linearCoeff (fderiv ℝ (B.motion t ∘ g) z)

theorem analytic_beltramiParameter {t : J → ℂ} {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (h : B.motion t ∘ g =ᶠ[𝓝 z] id) :
    AnalyticAt ℂ (B.beltramiParameter g z) t ∧ B.beltramiParameter g z t = 0 := by
  let L := fun p => fderiv ℝ (B.motion p ∘ g) z
  have hi : L t = ContinuousLinearMap.id ℝ ℂ := by unfold L; rw [h.fderiv_eq,fderiv_id]
  have ha (v : ℂ) : AnalyticAt ℂ (fun p => L p v) t := by
    have he (p : J → ℂ) : L p v = fderiv ℝ (B.motion p) (g z) (fderiv ℝ g z v) :=
      DFunLike.congr_fun (fderiv_comp z ((B.smooth_plane p).differentiable one_ne_zero _) hg) v
    simp_rw [he]
    exact B.analytic_differential _ _ t
  have h₁ : AnalyticAt ℂ (fun p => linearCoeff (L p)) t :=
    ((ha 1).sub (analyticAt_const.mul (ha Complex.I))).div_const
  have h₂ : AnalyticAt ℂ (fun p => antiCoeff (L p)) t :=
    ((ha 1).add (analyticAt_const.mul (ha Complex.I))).div_const
  have hl : linearCoeff (L t) = 1 := by rw [hi]; norm_num [linearCoeff,Complex.I_mul_I]
  have hz : antiCoeff (L t) = 0 := by rw [hi]; simp [antiCoeff,Complex.I_mul_I]
  exact ⟨h₂.div h₁ (by rw [hl]; exact one_ne_zero),by change antiCoeff (L t) / _ = 0; rw [hz,zero_div]⟩

end ZilberPink.Energy.Cut.MotionBumps
