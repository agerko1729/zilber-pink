import ZilberPink.ComplexPoints

/-!
# Holomorphic curves into a projective model

At each argument the map lands locally in an affine
chart and its chart coordinates are analytic.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

def HolomorphicCurveAt (f : ℂ → X) (z : ℂ) : Prop :=
  ∃ j, (∀ᶠ t in 𝓝 z, M.rep (f t) j ≠ 0) ∧ AnalyticAt ℂ (M.chart j ∘ f) z

variable {M} {f g : ℂ → X} {z : ℂ}

theorem HolomorphicCurveAt.congr (hf : M.HolomorphicCurveAt f z) (he : f =ᶠ[𝓝 z] g) :
    M.HolomorphicCurveAt g z := by
  obtain ⟨j,hj,ha⟩ := hf
  refine ⟨j,?_,ha.congr (he.fun_comp _)⟩
  filter_upwards [hj,he] with t ht he
  rwa [← he]

theorem HolomorphicCurveAt.comp {g : ℂ → ℂ} (hf : M.HolomorphicCurveAt f (g z))
    (hg : AnalyticAt ℂ g z) : M.HolomorphicCurveAt (f ∘ g) z := by
  obtain ⟨j,hj,ha⟩ := hf
  exact ⟨j,hg.continuousAt.eventually hj,ha.comp hg⟩

theorem HolomorphicCurveAt.plot (hf : M.HolomorphicCurveAt f z) :
    M.Plot (fun t : Vec 1 => f (z + t 0)) := by
  obtain ⟨j,hj,ha⟩ := hf
  let a := fun t : Vec 1 => z + t 0
  have h₀ : a 0 = z := add_zero _
  have h : AnalyticAt ℂ a 0 := analyticAt_const.fun_add (analyticAt_pi_iff.mp analyticAt_id _)
  have ht : Tendsto a (𝓝 0) (𝓝 z) := by simpa only [h₀] using h.continuousAt.tendsto
  exact ⟨j,ht.eventually hj,ha.comp_of_eq h h₀⟩

theorem HolomorphicCurveAt.continuousAt (hf : M.HolomorphicCurveAt f z) :
    ContinuousAt (M.point ∘ f) z := by
  let c := fun (t : ℂ) (_ : Fin 1) => t - z
  have hc : Continuous c := continuous_pi fun _ => continuous_id.sub continuous_const
  have h := hf.plot.continuousAt_point.comp_of_eq hc.continuousAt
    (show c z = 0 from funext fun _ => sub_self z)
  simpa [Function.comp_def,c] using h

end ZilberPink.Coordinates.ProjectiveModel
