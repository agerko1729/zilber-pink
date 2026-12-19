import ZilberPink.YDWeakProduct
import ZilberPink.YDGradient

/-!
# Distributional flux in a planar chart

Assume the negative reciprocal has a locally finite positive
weak Laplacian. For positive locally Lipschitz energy the new
Laplacian is the sum of a weighted copy of the original measure
and the explicit log-gradient density against Euclidean area.
-/

namespace ZilberPink.Energy.Weak

open Set Filter MeasureTheory Function

noncomputable section

def potentialMeasure (e : ℂ → ℝ) (μ : Measure ℂ) : Measure ℂ :=
  weighted μ (multiplier ∘ e) + weighted volume (density e)

theorem density_le (e : ℂ → ℝ) (μ : Measure ℂ) :
    volume.withDensity (fun x => ENNReal.ofReal (flux (e x) * ‖fderiv ℝ (Real.log ∘ e) x‖^2)) ≤
      potentialMeasure e μ := by
  exact Measure.le_iff.mpr fun s _ => by
    rw [potentialMeasure,Measure.add_apply]
    exact le_add_of_nonneg_left zero_le

theorem potential_laplacian {U : Set ℂ} {e : ℂ → ℝ} {μ : Measure ℂ} (hU : IsOpen U)
    (hm : Measurable e) (hl : LocallyLipschitzOn U e) (hp : ∀ x ∈ U, 0 < e x)
    (h : Laplacian U (reciprocal ∘ e) μ) :
    Laplacian U (potential ∘ e) (potentialMeasure e μ) := by
  have ha : Measurable (multiplier ∘ e) := (hm.div (measurable_const.add hm)).pow_const 2
  have hd : Measurable (density e) :=
    ((measurable_const.mul hm).div ((measurable_const.add hm).pow_const 3)).mul
      ((measurable_fderiv ℝ (Real.log ∘ e)).norm.pow_const 2)
  refine h.product hU ha (local_comp hl fun x hx => smooth_multiplier (hp x hx))
    (fun _ _ => sq_nonneg _) (measurable_gradient _) hd fun B hB hu => ?_
  filter_upwards [(bounds_on_compact hU hl hB hu).2,ae_restrict_mem hB.isClosed.measurableSet] with x hx hb
  exact gradient_identities hx (hp x (hu hb))

end
end ZilberPink.Energy.Weak
