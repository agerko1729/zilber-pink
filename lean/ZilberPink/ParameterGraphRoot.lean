import ZilberPink.ParameterSeparable
import ZilberPink.ImplicitRoot

/-!
# A simple root as a holomorphic function of one complex parameter
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

variable {f : Poly} {t z : ℂ}

/-- This analytic graph describes all nearby zeros. -/
theorem exists_graph_root (hs : (f.map (evalRingHom t)).Separable)
    (hz : f.eval₂ (evalRingHom t) z = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g t ∧ g t = z ∧
      ∀ᶠ u in 𝓝 (t,z), f.eval₂ (evalRingHom u.1) u.2 = 0 ↔ u.2 = g u.1 := by
  let v : Coordinates.Vec 1 → Polynomial ℂ →+* ℂ := fun x => evalRingHom (x 0)
  let s : ℂ → Coordinates.Vec 1 := fun y _ => y
  have ha : AnalyticAt ℂ s t := analyticAt_pi_iff.mpr fun _ => analyticAt_id
  have hb (j : ℕ) : AnalyticAt ℂ (fun x => v x (f.coeff j)) (s t) := by
    have hh : AnalyticAt ℂ (fun x : Coordinates.Vec 1 => x 0) (s t) := analyticAt_pi_iff.mp analyticAt_id 0
    exact (AnalyticOnNhd.eval_polynomial (f.coeff j) _ (mem_univ _)).comp hh
  have he : (f.map (evalRingHom t)).eval z = 0 := by rwa [eval_map]
  have hd : f.derivative.eval₂ (evalRingHom t) z ≠ 0 := by
    rw [← eval_map,← derivative_map]
    exact hs.eval₂_derivative_ne_zero (RingHom.id ℂ) he
  obtain ⟨g,hg,ht,h⟩ := Coordinates.exists_analytic_root_of_coefficients v f hb hz hd
  refine ⟨g ∘ s,hg.comp ha,ht,?_⟩
  have hc : ContinuousAt (fun u : ℂ × ℂ => (u.2,s u.1)) (t,z) :=
    by unfold s; fun_prop
  exact hc.eventually h

end Equation
end
end ZilberPink.Energy.Characters
