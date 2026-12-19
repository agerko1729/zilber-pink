import ZilberPink.MovingPicardIntegral
import ZilberPink.AnalyticTranslation

/-!
# Holomorphic path coefficients with values in the Banach algebra of continuous functions
-/

namespace ZilberPink.MovingPicard

open Set Filter Metric
open scoped Topology unitInterval
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def pathCoeff (A : ℂ × E → ℂ) (z : E) : Scalar := by
  classical
  let φ := fun t : I => A (((t:ℝ):ℂ),z)
  exact if h : Continuous φ then ⟨φ,h⟩ else 0

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem coeff_eq {A : ℂ × E → ℂ} {x : E} {p : Scalar}
    (h : ∀ t : I, p t = A (((t:ℝ):ℂ),x)) : pathCoeff A x = p := by
  have hc : Continuous (fun t : I => A (((t:ℝ):ℂ),x)) := by
    rw [← funext h]
    exact p.continuous
  unfold pathCoeff
  simp only [dif_pos hc]
  exact ContinuousMap.ext fun t => (h t).symm

theorem pathCoeff_analytic {A : ℂ × E → ℂ} {x : E} (h : ∀ t : I, AnalyticAt ℂ A (((t:ℝ):ℂ),x)) :
    AnalyticAt ℂ (pathCoeff A) x ∧ ∀ t : I, pathCoeff A x t = A (((t:ℝ):ℂ),x) := by
  let p : C(I,ℂ × E) := ⟨fun t => (((t:ℝ):ℂ),x),by fun_prop⟩
  obtain ⟨H,hH,hp⟩ := ComplexGerms.analytic_translation p h
  let q := fun z : E => ((0:ℂ),z-x)
  have hq : AnalyticAt ℂ q x := analyticAt_const.prod (analyticAt_id.sub analyticAt_const)
  have h₀ : q x = 0 := by simp [q]
  have he : ∀ᶠ z in 𝓝 x, ∀ t : I, H (q z) t = A (((t:ℝ):ℂ),z) := by
    rw [← h₀] at hp
    filter_upwards [hq.continuousAt.eventually hp] with z hz t
    rw [hz]
    congr 1
    change (0 + ((t:ℝ):ℂ),z-x+x) = _
    rw [zero_add,sub_add_cancel]
  have ht : H ∘ q =ᶠ[𝓝 x] pathCoeff A := he.mono fun z h => (coeff_eq h).symm
  refine ⟨(hH.comp_of_eq hq h₀).congr ht,?_⟩
  rw [← ht.self_of_nhds]
  exact he.self_of_nhds

end
end ZilberPink.MovingPicard
