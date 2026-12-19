import ZilberPink.MidpointWeight
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Passing approximate midpoints to a complete space
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

variable [CompleteSpace X] {a b : X}

theorem WeightedTest.exists_midpoint (h : WeightedTest a b) (ha : Approximates a b) :
    ∃ z, Midpoint a b z := by
  let r : ℕ → ℝ := fun n => (1/2:ℝ)^n
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose u hu using fun n => ha (r n) (by unfold r; positivity)
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
    refine ⟨N,fun m hm n hn => ?_⟩
    have hw := h (u m) (u n) 1 one_pos
    nlinarith only [hw,hu m,hu n,hN m hm,hN n hn,hε]
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  have hp : Continuous (penalty a b) := by unfold penalty; fun_prop
  have hs : penalty a b z ≤ 0 :=
    le_of_tendsto_of_tendsto' ((hp.tendsto z).comp hz) hlim (fun n => (hu n).le)
  exact ⟨z,h.midpoint (hs.antisymm (penalty_nonneg _ _ _))⟩

end
end ZilberPink.Trace.Rectangle
