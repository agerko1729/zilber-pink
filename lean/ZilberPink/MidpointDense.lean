import ZilberPink.MidpointLimit
import Mathlib.Topology.DenseEmbedding

/-!
# Transferring existence of arbitrarily small midpoint defects from a dense set
-/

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
