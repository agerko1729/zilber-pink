import ZilberPink.DiskGaugeRule
import ZilberPink.DiskGaugeGlobal

/-!
# A common neighborhood for all scalar residuals
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open DiskFlow Metric
variable {x z : ℂ} {M N : Mat r} {S : Set ℂ}

theorem analytic_residual (hA : ∀ i, AnalyticAt ℂ (A i) z) (hB : ∀ i, AnalyticAt ℂ (B i) z)
    (hf : AnalyticAt ℂ F z) (hg : AnalyticAt ℂ G z) (q : Rule r) :
    AnalyticAt ℂ (fun t => residual a A B F G t q) z := by
  cases q with
  | coeff i j =>
    by_cases h : a i < a j
    · simpa only [residual,if_pos h] using analytic_entry hf i j
    simp only [residual,if_neg h]
    exact analyticAt_const
  | inverse i j => exact (analytic_entry (hg.fun_mul hf) i j).sub analyticAt_const
  | operation u v i =>
    have hw : AnalyticAt ℂ (fun t => (F t).mulVec (bracket A t u v)) z :=
      analytic_action hf (analytic_bracket hA analyticAt_const analyticAt_const)
    have hw' : AnalyticAt ℂ (fun t => bracket B t ((F t).mulVec u) ((F t).mulVec v)) z :=
      analytic_bracket hB (analytic_action hf analyticAt_const) (analytic_action hf analyticAt_const)
    exact (analyticAt_pi_iff.mp hw i).sub (analyticAt_pi_iff.mp hw' i)

theorem germ_of_defects (hA : ∀ i, AnalyticAt ℂ (A i) x) (hB : ∀ i, AnalyticAt ℂ (B i) x)
    (h : ∀ᶠ z in 𝓝 x, Between (A none) (B none) F z ∧ Between (B none) (A none) G z)
    (hk : ∀ j, ∀ᶠ z in 𝓝 x, defects a A B F G j z = 0) : Germ a A B x (F x) := by
  have ha : ∀ᶠ z in 𝓝 x, ∀ i, AnalyticAt ℂ (A i) z := eventually_all.mpr fun i => (hA i).eventually_analyticAt
  have hb : ∀ᶠ z in 𝓝 x, ∀ i, AnalyticAt ℂ (B i) z := eventually_all.mpr fun i => (hB i).eventually_analyticAt
  obtain ⟨R,hR,ht⟩ := Metric.mem_nhds_iff.mp (h.and (ha.and hb))
  have hf : DifferentiableOn ℂ F (ball x R) := fun _ hz => (ht hz).1.1.differentiableAt.differentiableWithinAt
  have hg : DifferentiableOn ℂ G (ball x R) := fun _ hz => (ht hz).1.2.differentiableAt.differentiableWithinAt
  have hd (q) : AnalyticOnNhd ℂ (defects a A B F G q) (ball x R) := by
    intro t h₀
    have h₁ := hf.analyticAt (isOpen_ball.mem_nhds h₀)
    have h₂ := hg.analyticAt (isOpen_ball.mem_nhds h₀)
    rcases q with ⟨(_|_),j⟩
    · exact analytic_residual (ht h₀).2.2 (ht h₀).2.1 h₂ h₁ j
    exact analytic_residual (ht h₀).2.1 (ht h₀).2.2 h₁ h₂ j
  refine ⟨F,G,rfl,?_⟩
  filter_upwards [ball_mem_nhds x hR] with z hz
  refine ⟨(ht hz).1.1,(ht hz).1.2,agreement_iff.mpr fun q => ?_⟩
  exact (hd q).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball x R).isPreconnected (mem_ball_self hR) (hk q) hz

theorem Germ.test (h : Germ a A B x M) (T) : JetTest a A B x T := by
  obtain ⟨F,G,_,h⟩ := h
  refine ⟨F,G,h.mono (fun _ ht => ⟨ht.1,ht.2.1⟩),fun q _ => ?_⟩
  have he : defects a A B F G q.1 =ᶠ[𝓝 x] (fun _ => 0) := h.mono fun _ ht => agreement_iff.mp ht.2.2 _
  rw [he.iteratedDeriv_eq q.2]
  simp

end FilteredLine
end
end ZilberPink.Fuchsian
