import ZilberPink.MidpointWeight
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.DenseEmbedding

/-!
# Transferring existence of arbitrarily small midpoint defects from a dense set
-/

/-!
## Passing approximate midpoints to a complete space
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

/-! ## Approximation from a dense subset -/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

variable {Y : Type*} {f : Y → X}

private theorem near_half {a b x y z : X} {δ : ℝ} (hd : 0 < δ)
    (hx : dist a x < δ) (hy : dist b y < δ) (hz : penalty x y z < δ^2) :
    dist a z ≤ dist a b/2 + 3*δ := by
  have he : 2*dist x z - dist x y < δ := by nlinarith only [penalty_doubles x y z,hz,hd]
  linarith only [he,dist_triangle a x z,dist_triangle x a y,dist_triangle a b y,dist_comm x a,hx,hy,hd]

theorem approximates_of_dense (hf : DenseRange f) (h : ∀ x y, Approximates (f x) (f y))
    (a b : X) : Approximates a b := by
  intro ε hε
  let C := 12*dist a b+37
  have hc : 0 < C := by unfold C; positivity
  let δ := min 1 (ε/C)
  have hd : 0 < δ := lt_min one_pos (div_pos hε hc)
  have he : δ*C ≤ ε := (le_div_iff₀ hc).mp (min_le_right _ _)
  have hh : δ*δ ≤ δ := by simpa using mul_le_mul_of_nonneg_left (show δ ≤ 1 from min_le_left _ _) hd.le
  obtain ⟨x,hx⟩ := hf.exists_dist_lt a hd
  obtain ⟨y,hy⟩ := hf.exists_dist_lt b hd
  obtain ⟨z,hz⟩ := h x y (δ^2) (sq_pos_of_pos hd)
  refine ⟨z,?_⟩
  have hp := pow_le_pow_left₀ dist_nonneg (near_half hd hx hy hz) 2
  rw [penalty_swap] at hz
  have hq := pow_le_pow_left₀ dist_nonneg (near_half hd hy hx hz) 2
  rw [dist_comm b a] at hq
  unfold C at he
  unfold penalty
  linarith only [hp,hq,hh,he,hd]

end
end ZilberPink.Trace.Rectangle
