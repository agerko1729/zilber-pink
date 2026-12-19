import ZilberPink.TupleSpecialization
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Segment

/-!
# Analytic germs from all algebraic directions

No common radius for the vanishing statements on the
individual lines is assumed. The identity theorem first
extends each of them in a common ball of analyticity.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter Metric Set
open scoped Topology

abbrev Vec (d : ℕ) := Fin d → ℂ

variable {d : ℕ} {f : Vec d → ℂ}

theorem along_analytic (hf : AnalyticAt ℂ f 0) (v : Vec d) :
    AnalyticAt ℂ (fun z : ℂ => f (z • v)) 0 := by
  have h : AnalyticAt ℂ f ((0 : ℂ) • v) := by rwa [zero_smul]
  exact h.comp (f := fun z : ℂ => z • v) (analyticAt_id.smul analyticAt_const)

theorem along_tendsto (v : Vec d) : Tendsto (fun z : ℂ => z • v) (𝓝 0) (𝓝 0) := by
  simpa only [zero_smul] using (show Continuous (fun z : ℂ => z • v) by fun_prop).tendsto 0

theorem germ_of_directions (hf : AnalyticAt ℂ f 0)
    (hline : ∀ v : Vec d, (∀ i, IsAlgebraic ℚ (v i)) → ∀ᶠ z : ℂ in 𝓝 0, f (z • v) = 0) :
    ∀ᶠ x in 𝓝 0, f x = 0 := by
  obtain ⟨R, hR, ha⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hsmall : ball (0 : Vec d) (R / 2) ⊆ ball 0 R := ball_subset_ball (half_le_self hR.le)
  have hzero (v : Vec d) (hv : v ∈ ball 0 (R / 2)) (hva : ∀ i, IsAlgebraic ℚ (v i)) : f v = 0 := by
    have hh : AnalyticOnNhd ℂ (fun z : ℂ => f (z • v)) (ball 0 2) := by
      intro z hz
      have hm : z • v ∈ ball 0 R := by
        rw [mem_ball_zero_iff, norm_smul]
        exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg v)).trans_lt
          (by linarith only [mem_ball_zero_iff.mp hv])
      exact (ha hm).comp (f := fun z : ℂ => z • v) (analyticAt_id.smul analyticAt_const)
    have h₁ : (1 : ℂ) ∈ ball 0 2 := by simp
    have h := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self zero_lt_two) (hline v hva) h₁
    simpa only [one_smul, Pi.zero_apply] using h
  filter_upwards [ball_mem_nhds (0 : Vec d) (half_pos hR)] with v hv
  by_contra hn
  have ht := (ha (hsmall hv)).continuousAt.eventually_ne hn
  obtain ⟨x, ⟨hx, hx'⟩, hxa, _⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense v) _
    (inter_mem (isOpen_ball.mem_nhds hv) ht)
  exact hx' (hzero x hx hxa)

end ZilberPink.OrbitDescent.Jet
