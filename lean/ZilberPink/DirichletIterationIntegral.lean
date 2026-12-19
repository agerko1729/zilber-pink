import ZilberPink.DirichletIterationBounds
import ZilberPink.DirichletIntegral

/-!
# Bounding three derivatives of an integrated scalar field
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {K : Set ℂ} {u : ℂ} {f : Point → ℝ}

theorem parts_total (hk : IsCompact K) (l : List ℂ) (h : Along K f u) :
    parts l (total K f) u = total K (parts (l.map fun v => (v,0)) f) u := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    have he : D v (total K f) =ᶠ[𝓝 u] total K (D (v,0) f) := by
      filter_upwards [h.near hk] with s hs
      rw [D,(hs.fromIntegral hk).fderiv,total,ContinuousLinearMap.integral_apply (hs.derivative.integrable hk)]
      rfl
    exact (parts_congr l he).eq_of_nhds.trans (ih fun z hz => (h z hz).D _)

theorem integrated_third (hk : IsCompact K) {s C : ℝ} (h : Along K f s)
    (hb : ∀ z ∈ K, ‖parts [(1,0),(1,0),(1,0)] f (s,z)‖ ≤ C)
    {a : ℝ → ℝ} (he : a =ᶠ[𝓝 s] total K f ∘ Complex.ofRealCLM) :
    DifferentiableAt ℝ a s ∧ DifferentiableAt ℝ (deriv a) s ∧
      DifferentiableAt ℝ (deriv (deriv a)) s ∧ |deriv (deriv (deriv a)) s| ≤ C * volume.real K := by
  have hh := h.smooth_total hk
  have ha : Smooth a s := by
    filter_upwards [eventually_eventually_nhds.mpr he,(Complex.continuous_ofReal.tendsto s).eventually hh] with x hx hy
    exact (hy.comp x Complex.ofRealCLM.contDiff.contDiffAt).congr_of_eventuallyEq hx
  have hd (b : ℝ → ℝ) : deriv b = D 1 b := rfl
  simp only [hd]
  refine ⟨ha.diff,(ha.D 1).diff,((ha.D 1).D 1).diff,?_⟩
  have ht := ((parts_congr [1,1,1] he).eq_of_nhds.trans (parts_linear [1,1,1] Complex.ofRealCLM hh)).trans
    (parts_total hk _ h)
  change ‖parts [1,1,1] a s‖ ≤ _
  rw [ht]
  exact norm_setIntegral_le_of_norm_le_const hk.measure_lt_top hb

end
end ZilberPink.Energy.Dirichlet.Weighted
